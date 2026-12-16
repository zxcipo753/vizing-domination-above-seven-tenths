module

public import Vizing73.CoveringCosts

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset SimpleGraph

namespace Vizing73

noncomputable section

def componentValue (n : ℕ) : ℕ := (n + 3*(n%2))/2

theorem twice_value (n : ℕ) : 2 * componentValue n = n + 3*(n%2) := by
  unfold componentValue
  omega

namespace Matching

variable {A V : Type} [Fintype A] [Fintype V] {G : SimpleGraph V}

-- A perfect matching pairs all atoms. Each pair can be covered with one center.
def link (G : SimpleGraph V) (f : A → Finset V) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ z, f x ∪ f y ⊆ closedNbhd G z
  symm := ⟨fun _ _ h => by
    obtain ⟨hne,z,hz⟩ := h
    exact ⟨hne.symm,z,by rwa [union_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem paired_cover {f : A → Finset V} {L : SimpleGraph A} {M : L.Subgraph}
    (hm : M.IsPerfectMatching) (hl : ∀ x y, L.Adj x y → ∃ z, f x ∪ f y ⊆ closedNbhd G z) :
    2 * need G (univ.biUnion f) ≤ Fintype.card A := by
  have hp := Subgraph.isPerfectMatching_iff.mp hm
  have hex : ∀ x, ∃ y, M.Adj x y ∧ ∀ z, M.Adj x z → z = y := hp
  choose σ he hu using hex
  have hi (x : A) : σ (σ x) = x := (hu (σ x) _ (he x).symm).symm
  have ha (B : Finset A) (hs : ∀ x ∈ B, σ x ∈ B) :
      2 * need G (B.biUnion f) ≤ B.card := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      rcases B.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp [need, domNumSubset_empty]
      have hy := hs x hx
      have hne := (he x).ne
      obtain ⟨z,hz⟩ := hl _ _ (he x).adj_sub
      let C := B \ {x,σ x}
      have hsub : ({x,σ x} : Finset A) ⊆ B := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      have hcard : C.card + 2 = B.card := by
        simpa [C,hne] using card_sdiff_add_card_eq_card hsub
      have hlt : C ⊂ B := ⟨sdiff_subset,fun e => by have := card_le_card e; omega⟩
      have hc : ∀ a ∈ C, σ a ∈ C := by
        intro a ha
        simp only [C,mem_sdiff,mem_insert,mem_singleton] at ha ⊢
        refine ⟨hs _ ha.1,?_⟩
        intro e
        have e' : a = σ (σ a) := (hi a).symm
        rcases e with e | e
        · exact ha.2 (.inr (e'.trans (congrArg σ e)))
        · exact ha.2 (.inl (e'.trans ((congrArg σ e).trans (hi x))))
      have hb : B.biUnion f ⊆ C.biUnion f ∪ (f x ∪ f (σ x)) := by
        intro a ha
        obtain ⟨b,hb,hab⟩ := mem_biUnion.mp ha
        by_cases hm' : b ∈ ({x,σ x} : Finset A)
        · apply mem_union_right
          simp only [mem_insert,mem_singleton] at hm'
          rcases hm' with rfl | rfl
          · exact mem_union_left _ hab
          · exact mem_union_right _ hab
        · exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,hm'⟩,hab⟩)
      have h1 := ih C hlt hc
      have h2 := need_subadd G hb
      have h3 := need_one G hz
      omega
  simpa using ha univ (fun _ _ => mem_univ _)

abbrev leftover (L : SimpleGraph A) (X : Set A) := ((⊤ : L.Subgraph).deleteVerts X).coe

theorem residual_count (L : SimpleGraph A) (X : Set A) :
    X.ncard + Nat.card ((⊤ : L.Subgraph).deleteVerts X).verts = Fintype.card A := by
  rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, ← Set.compl_eq_univ_sdiff, Nat.card_coe_set_eq,
    Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]

-- The parity improvement is needed when the padding is two below the deficiency.
theorem tutte_barrier (L : SimpleGraph A) (hev : Even (Fintype.card A))
    (hn : ¬ ∃ M : L.Subgraph, M.IsPerfectMatching) :
    ∃ X : Set A, X.ncard + 2 ≤ (leftover L X).oddComponents.ncard ∧
      ∀ u : A, (∀ v, u ≠ v → L.Adj u v) → u ∈ X := by
  rw [SimpleGraph.tutte] at hn
  push Not at hn
  obtain ⟨X,hx⟩ := hn
  change X.ncard < (leftover L X).oddComponents.ncard at hx
  have hc := residual_count L X
  have hpar := odd_ncard_oddComponents (leftover L X)
  rw [Nat.odd_iff,Nat.odd_iff] at hpar
  rw [Nat.even_iff] at hev
  have h2 : X.ncard + 2 ≤ (leftover L X).oddComponents.ncard := by omega
  refine ⟨X,h2,?_⟩
  intro u hu
  by_contra hm
  let B := (⊤ : L.Subgraph).deleteVerts X
  let v : B.verts := ⟨u,trivial,hm⟩
  have he (a : B.verts) : B.coe.connectedComponentMk v = B.coe.connectedComponentMk a := by
    by_cases e : u = a.val
    · exact congrArg B.coe.connectedComponentMk (Subtype.ext e)
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact Subgraph.Adj.coe ((Subgraph.deleteVerts_adj (G' := (⊤ : L.Subgraph)) (s := X)).mpr
      ⟨trivial,hm,trivial,a.property.2,hu _ e⟩)
  have hs : B.coe.oddComponents.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro c _ d _
    obtain ⟨x,hx'⟩ := c.nonempty_supp
    obtain ⟨y,hy'⟩ := d.nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hx' hy'
    exact hx'.symm.trans ((he x).symm.trans ((he y).trans hy'))
  exact (show 1 < X.ncard + 2 by omega).not_ge (h2.trans hs)

theorem sum_orders (L : SimpleGraph A) [Fintype L.ConnectedComponent] :
    (∑ c : L.ConnectedComponent, c.supp.ncard) = Nat.card A := by
  rw [Nat.card_eq_fintype_card,← card_univ]
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset A)) (t := (univ : Finset L.ConnectedComponent))
    (f := L.connectedComponentMk) (fun _ _ => mem_univ _)
  rw [h]
  apply sum_congr rfl
  intro c _
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext
  simp [ConnectedComponent.mem_supp_iff]

theorem sum_values (L : SimpleGraph A) [Fintype L.ConnectedComponent] :
    2 * (∑ c : L.ConnectedComponent, componentValue c.supp.ncard) =
      Nat.card A + 3 * L.oddComponents.ncard := by
  have h1 := sum_orders L
  have h2 : (∑ c : L.ConnectedComponent, c.supp.ncard % 2) = L.oddComponents.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    have he : L.oddComponents.toFinset =
        univ.filter (fun c : L.ConnectedComponent => Odd c.supp.ncard) := by
      ext; simp [oddComponents]
    rw [he,card_filter]
    apply sum_congr rfl
    intro c _
    by_cases ho : Odd c.supp.ncard
    · rw [ite_eq_left ho]; exact (Nat.odd_iff.mp ho)
    · rw [ite_eq_right ho]; exact Nat.not_odd_iff.mp ho
  rw [mul_sum]
  simp only [twice_value,sum_add_distrib,← mul_sum,h1,h2]

end Matching

variable {V : Type} [Fintype V]

def Separated {I : Type} (G : SimpleGraph V) (J : Finset I) (C : I → Finset V) : Prop :=
  (J : Set I).PairwiseDisjoint fun i => closedNbhdSet G (C i)

end

end Vizing73
