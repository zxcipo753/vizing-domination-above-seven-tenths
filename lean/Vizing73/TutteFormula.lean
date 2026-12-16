module

public import Vizing73.TutteBerge

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open SimpleGraph Finset
open scoped Classical

namespace Vizing73.Matching

variable {V W : Type}

def pad (G : SimpleGraph V) (W : Type) : SimpleGraph (V ⊕ W) where
  Adj x y := match x,y with
    | .inl a,.inl b => G.Adj a b
    | .inr a,.inr b => a ≠ b
    | _,_ => True
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact G.irrefl h
    · exact h rfl⟩

theorem pad_perfect {G : SimpleGraph V} {M : G.Subgraph} (hm : M.IsMatching) :
    ∃ N : (pad G (↥(M.vertsᶜ : Set V))).Subgraph, N.IsPerfectMatching := by
  let W := ↥(M.vertsᶜ : Set V)
  let R : V ⊕ W → V ⊕ W → Prop := fun x y => match x,y with
    | .inl a,.inl b => M.Adj a b
    | .inl a,.inr b => a = b.val
    | .inr a,.inl b => a.val = b
    | .inr _,.inr _ => False
  let N : (pad G W).Subgraph := {
    verts := Set.univ
    Adj := R
    adj_sub := by
      intro v w h
      cases v <;> cases w
      · exact M.adj_sub h
      · trivial
      · trivial
      · exact False.elim h
    edge_vert := fun _ => trivial
    symm := ⟨fun x y h => by
      cases x <;> cases y
      · exact M.symm.symm _ _ h
      · exact Eq.symm h
      · exact Eq.symm h
      · exact h⟩ }
  refine ⟨N,Subgraph.isPerfectMatching_iff.mpr ?_⟩
  rintro (v|w)
  · by_cases hv : v ∈ M.verts
    · obtain ⟨u,hu,he⟩ := hm hv
      refine ⟨Sum.inl u,hu,?_⟩
      rintro (a|b) h
      · exact congrArg Sum.inl (he _ h)
      · have e : v = b.val := h
        exact (b.property (e ▸ hv)).elim
    · let x : W := ⟨v,hv⟩
      refine ⟨Sum.inr x,show v = x.val from rfl,?_⟩
      rintro (a|b) h
      · exact (hv (M.edge_vert (show M.Adj v a from h))).elim
      · exact congrArg Sum.inr (Subtype.ext (show v = b.val from h).symm)
  · refine ⟨Sum.inl w.val,show w.val = w.val from rfl,?_⟩
    rintro (a|b) h
    · exact congrArg Sum.inl (show w.val = a from h).symm
    · exact False.elim h

theorem restrict_pad [Fintype V] [Fintype W] {G : SimpleGraph V}
    {N : (pad G W).Subgraph} (hn : N.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ Fintype.card W := by
  let R := fun x y : V => N.Adj (Sum.inl x) (Sum.inl y)
  let M : G.Subgraph := {
    verts := {x | ∃ y, R x y}
    Adj := R
    adj_sub := fun h => N.adj_sub h
    edge_vert := fun h => ⟨_,h⟩
    symm := ⟨fun _ _ h => N.adj_symm h⟩ }
  have hm : M.IsMatching := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,hy,fun _ hz => Sum.inl.inj (hn.1.eq_of_adj_left hz hy)⟩
  refine ⟨M,hm,?_⟩
  have he : ∀ x : ↥(M.vertsᶜ : Set V), ∃ y, N.Adj (.inl x.val) (.inr y) := by
    intro x
    obtain ⟨y,hy,_⟩ := hn.1 (hn.2 (.inl x.val))
    cases y with
    | inl v => exact (x.property ⟨v,hy⟩).elim
    | inr w => exact ⟨w,hy⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Sum.inl.inj (hn.1.eq_of_adj_right (hf x) (h.symm ▸ hf y)))
  rw [← Nat.card_coe_set_eq,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hi

theorem odd_invariant {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  have he : e.connectedComponentEquiv '' G.oddComponents = H.oddComponents := by
    ext c
    obtain ⟨c,rfl⟩ := e.connectedComponentEquiv.surjective c
    have hi : e.connectedComponentEquiv c ∈ e.connectedComponentEquiv '' G.oddComponents ↔
        c ∈ G.oddComponents := by
      constructor
      · rintro ⟨x,hx,he⟩
        exact e.connectedComponentEquiv.injective he ▸ hx
      · exact fun hc => ⟨c,hc,rfl⟩
    rw [hi]
    have h := Nat.card_congr (ConnectedComponent.isoEquivSupp e c)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at h
    exact iff_of_eq (congrArg Odd h)
  rw [← he, Set.ncard_image_of_injective _ e.connectedComponentEquiv.injective]

theorem deletion_counts [Fintype V] [Fintype W] (G : SimpleGraph V)
    (X : Set V) (Y : Set (V ⊕ W))
    (hin : ∀ x, Sum.inl x ∈ Y ↔ x ∈ X) (hall : ∀ y, Sum.inr y ∈ Y) :
    Y.ncard = X.ncard + Fintype.card W ∧
    (leftover (pad G W) Y).oddComponents.ncard = (leftover G X).oddComponents.ncard := by
  let B := (⊤ : G.Subgraph).deleteVerts X
  let D := (⊤ : (pad G W).Subgraph).deleteVerts Y
  let f : B.verts → D.verts := fun x =>
    ⟨Sum.inl x.val,trivial,fun h => x.property.2 ((hin _).mp h)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      cases x with
      | inl v => exact ⟨⟨v,trivial,fun h => hx.2 ((hin _).mpr h)⟩,rfl⟩
      | inr w => exact (hx.2 (hall w)).elim
  let e : B.coe ≃g D.coe := {
    toEquiv := Equiv.ofBijective f hf
    map_rel_iff' := by
      intro x y
      change D.Adj (f x) (f y) ↔ B.Adj x y
      constructor
      · intro h
        have ha : G.Adj x.val y.val := D.coe_adj_sub (f x) (f y) h
        exact (Subgraph.deleteVerts_adj (G' := (⊤ : G.Subgraph)) (s := X)).mpr
          ⟨trivial,x.property.2,trivial,y.property.2,ha⟩
      · intro h
        have ha : G.Adj x.val y.val := B.coe_adj_sub x y h
        exact (Subgraph.deleteVerts_adj (G' := (⊤ : (pad G W).Subgraph)) (s := Y)).mpr
          ⟨trivial,(f x).property.2,trivial,(f y).property.2,ha⟩ }
  refine ⟨?_,(odd_invariant e).symm⟩
  have h1 : X.ncard + Nat.card B.verts = Fintype.card V := residual_count G X
  have h2 : Y.ncard + Nat.card D.verts = Fintype.card (V ⊕ W) := residual_count (pad G W) Y
  rw [Fintype.card_sum,← Nat.card_congr e.toEquiv] at h2
  omega

theorem deficiency_upper [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hm : M.IsMatching) (X : Set V) :
    (leftover G X).oddComponents.ncard ≤ X.ncard + M.vertsᶜ.ncard := by
  let W := ↥(M.vertsᶜ : Set V)
  let Y : Set (V ⊕ W) := {z | Sum.elim (fun x => x ∈ X) (fun _ => True) z}
  obtain ⟨h1,h2⟩ := deletion_counts G X Y (fun _ => Iff.rfl) (fun _ => trivial)
  have ht := (SimpleGraph.tutte.mp (pad_perfect hm)) Y
  change ¬ Y.ncard < (leftover (pad G W) Y).oddComponents.ncard at ht
  rw [h1,h2] at ht
  have hW : Fintype.card W = M.vertsᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq _
  rw [hW] at ht
  exact le_of_not_gt ht

end Vizing73.Matching

namespace Vizing73

open Matching

-- The witness X attains maximum odd-component deficiency, and M attains
-- maximum matched order. Every matching edge accounts for two vertices.
theorem tutte_berge_extremizers {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (ν : ℕ) (X : Set V), M.IsMatching ∧ M.verts.ncard = 2*ν ∧
      (∀ N : G.Subgraph, N.IsMatching → N.verts.ncard ≤ 2*ν) ∧
      (∀ Y : Set V, (leftover G Y).oddComponents.ncard ≤ Y.ncard + (Fintype.card V-2*ν)) ∧
      (leftover G X).oddComponents.ncard = X.ncard + (Fintype.card V-2*ν) := by
  have h0 : (⊥ : G.Subgraph).IsMatching := by intro v hv; exact False.elim hv
  obtain ⟨M,hM,hm⟩ := exists_max_image (univ.filter (fun N : G.Subgraph => N.IsMatching))
    (fun N => N.verts.ncard) ⟨⊥,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have h := (mem_filter.mp hM).2
  have he := h.even_card
  rw [← Set.ncard_eq_toFinset_card'] at he
  obtain ⟨ν,hν⟩ := he
  rw [← two_mul] at hν
  let D := M.vertsᶜ.ncard
  have hcard : 2*ν + D = Fintype.card V := by
    rw [← hν,← Nat.card_eq_fintype_card]
    exact Set.ncard_add_ncard_compl _
  have hub (X : Set V) : (leftover G X).oddComponents.ncard ≤ X.ncard+D :=
    deficiency_upper h X
  have hmax (N : G.Subgraph) (hn : N.IsMatching) : N.verts.ncard ≤ 2*ν :=
    (hm _ (mem_filter.mpr ⟨mem_univ _,hn⟩)).trans_eq hν
  suffices ∃ X : Set V, X.ncard+D ≤ (leftover G X).oddComponents.ncard by
    obtain ⟨X,hX⟩ := this
    refine ⟨M,ν,X,h,hν,hmax,?_⟩
    rw [show Fintype.card V-2*ν = D by omega]
    exact ⟨hub,le_antisymm (hub X) hX⟩
  by_cases hsmall : D < 2
  · refine ⟨∅,?_⟩
    have hc := residual_count G ∅
    have hp := odd_ncard_oddComponents (leftover G ∅)
    rw [Nat.odd_iff,Nat.odd_iff] at hp
    rw [Set.ncard_empty] at hc ⊢
    omega
  let W := Fin (D-2)
  have hw : Fintype.card W = D-2 := Fintype.card_fin _
  have hev : Even (Fintype.card (V ⊕ W)) := by
    rw [Fintype.card_sum,Nat.even_iff]
    omega
  have hn : ¬ ∃ N : (pad G W).Subgraph, N.IsPerfectMatching := by
    rintro ⟨N,hN⟩
    obtain ⟨Q,hQ,hq⟩ := restrict_pad hN
    have hc := Set.ncard_add_ncard_compl Q.verts
    rw [Nat.card_eq_fintype_card] at hc
    have := hmax Q hQ
    omega
  obtain ⟨Y,hY,hh⟩ := tutte_barrier (pad G W) hev hn
  have hall (y : W) : Sum.inr y ∈ Y := by
    apply hh
    rintro (v|w) hne
    · trivial
    · exact fun e => hne (congrArg Sum.inr e)
  let X : Set V := {v | Sum.inl v ∈ Y}
  obtain ⟨h1,h2⟩ := deletion_counts G X Y (fun _ => Iff.rfl) hall
  refine ⟨X,?_⟩
  rw [h2,h1] at hY
  omega

end Vizing73
