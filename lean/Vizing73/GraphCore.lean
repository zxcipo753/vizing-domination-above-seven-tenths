module

public import Mathlib

@[expose] public section

open scoped Classical

namespace Vizing73

variable {V W : Type*}

/-! ### 1. Core `rfl`-Auditable Graph Definitions -/

/-- The Cartesian product `G □ H` of two simple graphs. -/
def cartesianProduct (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hG, h2⟩ | ⟨h1, hH⟩
    · exact Or.inl ⟨hG.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, hH.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨hG, _⟩ | ⟨_, hH⟩
    · exact G.loopless.irrefl x.1 hG
    · exact H.loopless.irrefl x.2 hH⟩

/-- Closed-neighborhood adjacency (`x = y ∨ G.Adj x y`). -/
def closedAdj (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ G.Adj x y

/-- `S` dominates `U` in `G` if every `u ∈ U` lies in the closed neighborhood of some `s ∈ S`. -/
def IsDominating (G : SimpleGraph V) (S U : Set V) : Prop :=
  ∀ u ∈ U, ∃ s ∈ S, s = u ∨ G.Adj s u

/-- `S` is a dominating set of `G` if it dominates `Set.univ`. -/
def IsDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsDominating G S Set.univ

/-- Minimum cardinality of a set `S` dominating `U` in `G` (`γ_G(U)`). -/
noncomputable def domNumSubset (G : SimpleGraph V) [Fintype V] (U : Set V) : ℕ :=
  sInf { n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominating G (S : Set V) U }

/-- Domination number `γ(G) = γ_G(V(G))`. -/
noncomputable def domNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  domNumSubset G Set.univ

/-- `P` is a 2-packing in `G` if its vertices have pairwise disjoint closed neighborhoods. -/
def IsPacking (G : SimpleGraph V) (P : Set V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z : V, ¬((z = x ∨ G.Adj z x) ∧ (z = y ∨ G.Adj z y))

/-- Maximum cardinality of a 2-packing in `G` (`ρ(G)`). -/
noncomputable def packingNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  sSup { n : ℕ | ∃ P : Finset V, P.card = n ∧ IsPacking G (P : Set V) }

/-! ### 2. Closed Neighborhood Finsets -/

noncomputable def closedNbhd (G : SimpleGraph V) [Fintype V] (v : V) : Finset V :=
  Finset.univ.filter fun u => u = v ∨ G.Adj v u

noncomputable def openNbhd (G : SimpleGraph V) [Fintype V] (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj v u

noncomputable def closedNbhdSet (G : SimpleGraph V) [Fintype V] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

lemma mem_closedNbhd {G : SimpleGraph V} [Fintype V] {v u : V} :
    u ∈ closedNbhd G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbhd]

lemma mem_closedNbhd_symm {G : SimpleGraph V} [Fintype V] {v u : V} :
    u ∈ closedNbhd G v ↔ v ∈ closedNbhd G u := by
  simp only [mem_closedNbhd, eq_comm]
  exact or_congr_right ⟨fun h => h.symm, fun h => h.symm⟩

lemma self_mem_closedNbhd {G : SimpleGraph V} [Fintype V] (v : V) :
    v ∈ closedNbhd G v :=
  mem_closedNbhd.mpr (Or.inl rfl)

lemma mem_openNbhd {G : SimpleGraph V} [Fintype V] {v u : V} :
    u ∈ openNbhd G v ↔ G.Adj v u := by
  simp [openNbhd]

lemma closedNbhd_eq_insert_openNbhd {G : SimpleGraph V} [Fintype V] (v : V) :
    closedNbhd G v = insert v (openNbhd G v) := by
  ext u; simp [closedNbhd, openNbhd]

lemma not_mem_openNbhd_self {G : SimpleGraph V} [Fintype V] (v : V) :
    v ∉ openNbhd G v := by
  simp [openNbhd]

lemma mem_closedNbhdSet {G : SimpleGraph V} [Fintype V] {S : Finset V} {u : V} :
    u ∈ closedNbhdSet G S ↔ ∃ s ∈ S, s = u ∨ G.Adj s u := by
  simp only [closedNbhdSet, Finset.mem_biUnion, mem_closedNbhd, eq_comm]

lemma isDominating_iff_subset_closedNbhdSet {G : SimpleGraph V} [Fintype V]
    {S U : Finset V} :
    IsDominating G (S : Set V) (U : Set V) ↔ U ⊆ closedNbhdSet G S := by
  constructor
  · intro h u hu
    obtain ⟨s, hs, hsu⟩ := h u hu
    exact mem_closedNbhdSet.mpr ⟨s, hs, hsu⟩
  · intro h u hu
    obtain ⟨s, hs, hsu⟩ := mem_closedNbhdSet.mp (h hu)
    exact ⟨s, hs, hsu⟩

lemma isPacking_iff_disjoint_closedNbhd {G : SimpleGraph V} [Fintype V] {P : Finset V} :
    IsPacking G (P : Set V) ↔
      (P : Set V).PairwiseDisjoint (closedNbhd G) := by
  constructor
  · intro h x hx y hy hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : z = x ∨ G.Adj z x := by
      rcases mem_closedNbhd.mp hzx with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'.symm
    have h2 : z = y ∨ G.Adj z y := by
      rcases mem_closedNbhd.mp hzy with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'.symm
    exact h x hx y hy hxy z ⟨h1, h2⟩
  · intro h x hx y hy hxy z ⟨h1, h2⟩
    have hdisj := h hx hy hxy
    have hzx : z ∈ closedNbhd G x := by
      rw [mem_closedNbhd]
      rcases h1 with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'.symm
    have hzy : z ∈ closedNbhd G y := by
      rw [mem_closedNbhd]
      rcases h2 with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'.symm
    exact Finset.disjoint_left.mp hdisj hzx hzy

/-! ### 3. Basic Properties of `domNumSubset`, `domNum`, and `packingNum` -/

lemma domNumSubset_nonempty {G : SimpleGraph V} [Fintype V] (U : Set V) :
    { n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominating G (S : Set V) U }.Nonempty := by
  refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun u _ => ⟨u, Finset.mem_univ u, Or.inl rfl⟩⟩

lemma exists_min_dominatingSubset (G : SimpleGraph V) [Fintype V] (U : Set V) :
    ∃ S : Finset V, S.card = domNumSubset G U ∧ IsDominating G (S : Set V) U :=
  Nat.sInf_mem (domNumSubset_nonempty U)

lemma domNumSubset_le {G : SimpleGraph V} [Fintype V] {U : Set V} {S : Finset V}
    (hS : IsDominating G (S : Set V) U) : domNumSubset G U ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma domNumSubset_le_card (G : SimpleGraph V) [Fintype V] (U : Finset V) :
    domNumSubset G (U : Set V) ≤ U.card :=
  domNumSubset_le (fun u hu => ⟨u, hu, Or.inl rfl⟩)

lemma domNumSubset_empty (G : SimpleGraph V) [Fintype V] :
    domNumSubset G (∅ : Set V) = 0 :=
  Nat.eq_zero_of_le_zero (domNumSubset_le (S := ∅) (fun _ h => False.elim h))

lemma domNumSubset_mono {G : SimpleGraph V} [Fintype V] {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    domNumSubset G U₁ ≤ domNumSubset G U₂ := by
  obtain ⟨S, hcard, hdom⟩ := exists_min_dominatingSubset G U₂
  rw [← hcard]
  exact domNumSubset_le (fun u hu => hdom u (h hu))

lemma domNumSubset_union_le (G : SimpleGraph V) [Fintype V] (U₁ U₂ : Set V) :
    domNumSubset G (U₁ ∪ U₂) ≤ domNumSubset G U₁ + domNumSubset G U₂ := by
  obtain ⟨S₁, h1, hd1⟩ := exists_min_dominatingSubset G U₁
  obtain ⟨S₂, h2, hd2⟩ := exists_min_dominatingSubset G U₂
  calc
    domNumSubset G (U₁ ∪ U₂) ≤ (S₁ ∪ S₂).card := by
      apply domNumSubset_le
      intro u hu
      rcases hu with hu | hu
      · obtain ⟨s, hs, hsu⟩ := hd1 u hu
        exact ⟨s, Finset.mem_union_left S₂ hs, hsu⟩
      · obtain ⟨s, hs, hsu⟩ := hd2 u hu
        exact ⟨s, Finset.mem_union_right S₁ hs, hsu⟩
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = domNumSubset G U₁ + domNumSubset G U₂ := by rw [h1, h2]

lemma domNum_le_card_add_domNumSubset_compl (G : SimpleGraph V) [Fintype V] (S : Finset V) :
    domNum G ≤ S.card + domNumSubset G ((Finset.univ \ closedNbhdSet G S : Finset V) : Set V) := by
  obtain ⟨T, hTcard, hTdom⟩ :=
    exists_min_dominatingSubset G ((Finset.univ \ closedNbhdSet G S : Finset V) : Set V)
  calc
    domNum G ≤ (S ∪ T).card := by
      apply domNumSubset_le
      intro u _
      by_cases hu : u ∈ closedNbhdSet G S
      · obtain ⟨s, hs, hsu⟩ := mem_closedNbhdSet.mp hu
        exact ⟨s, Finset.mem_union_left T hs, hsu⟩
      · have hu' : u ∈ ((Finset.univ \ closedNbhdSet G S : Finset V) : Set V) := by
          simp [hu]
        obtain ⟨t, ht, htu⟩ := hTdom u hu'
        exact ⟨t, Finset.mem_union_right S ht, htu⟩
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ = S.card + domNumSubset G _ := by rw [hTcard]

lemma exists_min_dominating (G : SimpleGraph V) [Fintype V] :
    ∃ S : Finset V, S.card = domNum G ∧ IsDominatingSet G (S : Set V) :=
  exists_min_dominatingSubset G Set.univ

lemma domNum_le {G : SimpleGraph V} [Fintype V] {S : Finset V}
    (hS : IsDominatingSet G (S : Set V)) : domNum G ≤ S.card :=
  domNumSubset_le hS

lemma domNum_le_card (G : SimpleGraph V) [Fintype V] : domNum G ≤ Fintype.card V := by
  have := domNum_le (G := G) (S := Finset.univ) (fun u _ => ⟨u, Finset.mem_univ u, Or.inl rfl⟩)
  simpa using this

lemma domNum_pos (G : SimpleGraph V) [Fintype V] [Nonempty V] : 0 < domNum G := by
  obtain ⟨S, hcard, hdom⟩ := exists_min_dominating G
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨s, hs, _⟩ := hdom v (Set.mem_univ v)
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨s, hs⟩

lemma packing_set_bddAbove (G : SimpleGraph V) [Fintype V] :
    BddAbove { n : ℕ | ∃ P : Finset V, P.card = n ∧ IsPacking G (P : Set V) } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨P, rfl, _⟩
  exact Finset.card_le_univ P

lemma packing_set_nonempty (G : SimpleGraph V) [Fintype V] :
    { n : ℕ | ∃ P : Finset V, P.card = n ∧ IsPacking G (P : Set V) }.Nonempty :=
  ⟨0, ∅, Finset.card_empty, fun _ hx => by simp at hx⟩

lemma exists_max_packing (G : SimpleGraph V) [Fintype V] :
    ∃ P : Finset V, P.card = packingNum G ∧ IsPacking G (P : Set V) :=
  Nat.sSup_mem (packing_set_nonempty G) (packing_set_bddAbove G)

lemma card_le_packingNum {G : SimpleGraph V} [Fintype V] {P : Finset V}
    (hP : IsPacking G (P : Set V)) : P.card ≤ packingNum G :=
  le_csSup (packing_set_bddAbove G) ⟨P, rfl, hP⟩

lemma packingNum_pos (G : SimpleGraph V) [Fintype V] [Nonempty V] : 0 < packingNum G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : IsPacking G (({v} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  have hge : 1 ≤ packingNum G := by simpa using card_le_packingNum h1
  omega

lemma card_packing_le_card_dominating {G : SimpleGraph V} [Fintype V]
    {P S : Finset V} (hP : IsPacking G (P : Set V)) (hS : IsDominating G (S : Set V) (P : Set V)) :
    P.card ≤ S.card := by
  have hdisj := isPacking_iff_disjoint_closedNbhd.mp hP
  have hex : ∀ x ∈ P, ∃ s ∈ S, s ∈ closedNbhd G x := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hS x hx
    refine ⟨s, hs, mem_closedNbhd.mpr ?_⟩
    rcases hxs with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr h'.symm
  choose f hfS hfN using hex
  have hinj : Set.InjOn (fun x => if hx : x ∈ P then f x hx else x) (P : Set V) := by
    intro x hx y hy hxy
    have hx' : x ∈ P := hx
    have hy' : y ∈ P := hy
    simp only [hx', hy', ↓reduceDIte] at hxy
    by_contra hne
    have hd := hdisj hx hy hne
    exact Finset.disjoint_left.mp hd (hfN x hx') (hxy ▸ hfN y hy')
  have hmaps : Set.MapsTo (fun x => if hx : x ∈ P then f x hx else x) (P : Set V) (S : Set V) := by
    intro x hx
    have hx' : x ∈ P := hx
    simp only [hx', ↓reduceDIte]
    exact hfS x hx'
  exact Finset.card_le_card_of_injOn _ hmaps hinj

lemma packingNum_le_domNum (G : SimpleGraph V) [Fintype V] : packingNum G ≤ domNum G := by
  obtain ⟨P, hPcard, hP⟩ := exists_max_packing G
  obtain ⟨S, hScard, hS⟩ := exists_min_dominating G
  rw [← hPcard, ← hScard]
  exact card_packing_le_card_dominating hP (fun x _ => hS x (Set.mem_univ x))

lemma domNum_cartesianProduct_le_comm {A B : Type*} [Fintype A] [Fintype B]
    (GA : SimpleGraph A) (GB : SimpleGraph B) :
    domNum (cartesianProduct GA GB) ≤ domNum (cartesianProduct GB GA) := by
  obtain ⟨S, hScard, hS⟩ := exists_min_dominating (cartesianProduct GB GA)
  let S' : Finset (A × B) := S.image Prod.swap
  have hcard : S'.card = S.card := Finset.card_image_of_injective S Prod.swap_injective
  rw [← hScard, ← hcard]
  apply domNum_le
  intro ⟨a, b⟩ _
  obtain ⟨⟨b', a'⟩, hmem, hadj⟩ := hS (b, a) (Set.mem_univ _)
  refine ⟨(a', b'), Finset.mem_image.mpr ⟨(b', a'), hmem, rfl⟩, ?_⟩
  rcases hadj with hEq | hAdj
  · left; cases hEq; rfl
  · right
    change (GA.Adj a' a ∧ b' = b) ∨ (a' = a ∧ GB.Adj b' b)
    change (GB.Adj b' b ∧ a' = a) ∨ (b' = b ∧ GA.Adj a' a) at hAdj
    rcases hAdj with ⟨hB, hA⟩ | ⟨hB, hA⟩
    · exact Or.inr ⟨hA, hB⟩
    · exact Or.inl ⟨hA, hB⟩

lemma domNum_cartesianProduct_comm (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] :
    domNum (cartesianProduct G H) = domNum (cartesianProduct H G) :=
  le_antisymm (domNum_cartesianProduct_le_comm G H) (domNum_cartesianProduct_le_comm H G)

/-! ### 4. Disjoint-Copy Padding (Lemma `lem:padding`) -/

/-- Disjoint union of `m` copies of `G` on `Fin m × V`. -/
def disjointCopies (m : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj a b := a.1 = b.1 ∧ G.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.2 h.2⟩

lemma domNum_disjointCopies (m : ℕ) (G : SimpleGraph V) [Fintype V] :
    domNum (disjointCopies m G) = m * domNum G := by
  apply le_antisymm
  · obtain ⟨S, hScard, hS⟩ := exists_min_dominating G
    let S' : Finset (Fin m × V) := Finset.univ ×ˢ S
    have hcard : S'.card = m * domNum G := by
      simp [S', hScard]
    rw [← hcard]
    apply domNum_le
    intro ⟨i, v⟩ _
    obtain ⟨s, hs, hvs⟩ := hS v (Set.mem_univ v)
    refine ⟨(i, s), Finset.mem_product.mpr ⟨Finset.mem_univ i, hs⟩, ?_⟩
    rcases hvs with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, h'⟩
  · obtain ⟨S, hScard, hS⟩ := exists_min_dominating (disjointCopies m G)
    rw [← hScard]
    let slice (i : Fin m) : Finset V := (S.filter fun p => p.1 = i).image Prod.snd
    have hdom_slice (i : Fin m) : IsDominatingSet G (slice i : Set V) := by
      intro v _
      obtain ⟨⟨j, s⟩, hmem, hvs⟩ := hS (i, v) (Set.mem_univ _)
      have hji : j = i := by
        rcases hvs with hEq | hAdj
        · exact (Prod.mk.inj hEq).1
        · exact hAdj.1
      subst hji
      refine ⟨s, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(j, s),
          Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
      · rcases hvs with hEq | hAdj
        · exact Or.inl (Prod.mk.inj hEq).2
        · exact Or.inr hAdj.2
    have hcard_slice (i : Fin m) : domNum G ≤ (S.filter fun p => p.1 = i).card :=
      (domNum_le (hdom_slice i)).trans Finset.card_image_le
    calc
      m * domNum G = ∑ _i : Fin m, domNum G := by simp
      _ ≤ ∑ i : Fin m, (S.filter fun p => p.1 = i).card :=
          Finset.sum_le_sum fun i _ => hcard_slice i
      _ = S.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨i, v⟩; simp
          · intro i _ j _ hij
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter] at hp1 hp2
            exact hij (hp1.2.symm.trans hp2.2)

lemma packingNum_disjointCopies (m : ℕ) (G : SimpleGraph V) [Fintype V] :
    packingNum (disjointCopies m G) = m * packingNum G := by
  apply le_antisymm
  · obtain ⟨P, hPcard, hP⟩ := exists_max_packing (disjointCopies m G)
    rw [← hPcard]
    let slice (i : Fin m) : Finset V := (P.filter fun p => p.1 = i).image Prod.snd
    have hpack_slice (i : Fin m) : IsPacking G (slice i : Set V) := by
      intro x hx y hy hxy z ⟨h1, h2⟩
      obtain ⟨⟨ix, x'⟩, hxmem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨⟨iy, y'⟩, hymem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hix : ix = i := (Finset.mem_filter.mp hxmem).2
      have hiy : iy = i := (Finset.mem_filter.mp hymem).2
      have hne : (ix, x') ≠ (iy, y') := fun h => hxy (Prod.mk.inj h).2
      have hxP : (ix, x') ∈ P := (Finset.mem_filter.mp hxmem).1
      have hyP : (iy, y') ∈ P := (Finset.mem_filter.mp hymem).1
      apply hP (ix, x') hxP (iy, y') hyP hne (i, z)
      constructor
      · rcases h1 with rfl | h'; exact Or.inl (Prod.ext hix.symm rfl); exact Or.inr ⟨hix.symm, h'⟩
      · rcases h2 with rfl | h'; exact Or.inl (Prod.ext hiy.symm rfl); exact Or.inr ⟨hiy.symm, h'⟩
    have hcard_slice (i : Fin m) : (P.filter fun p => p.1 = i).card ≤ packingNum G := by
      have hinj : Set.InjOn Prod.snd ((P.filter fun p => p.1 = i) : Set (Fin m × V)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Prod.ext (ha'.trans hb'.symm) hab
      rw [← Finset.card_image_of_injOn hinj]
      exact card_le_packingNum (hpack_slice i)
    calc
      P.card = ∑ i : Fin m, (P.filter fun p => p.1 = i).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨i, v⟩; simp
          · intro i _ j _ hij
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter] at hp1 hp2
            exact hij (hp1.2.symm.trans hp2.2)
      _ ≤ ∑ _i : Fin m, packingNum G := Finset.sum_le_sum fun i _ => hcard_slice i
      _ = m * packingNum G := by simp
  · obtain ⟨P, hPcard, hP⟩ := exists_max_packing G
    let P' : Finset (Fin m × V) := Finset.univ ×ˢ P
    have hcard : P'.card = m * packingNum G := by simp [P', hPcard]
    rw [← hcard]
    apply card_le_packingNum
    intro ⟨i, x⟩ hx ⟨j, y⟩ hy hne ⟨k, z⟩ ⟨h1, h2⟩
    have hx' : x ∈ P := (Finset.mem_product.mp (Finset.mem_coe.mp hx)).2
    have hy' : y ∈ P := (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2
    have hki : k = i := by rcases h1 with hEq | hAdj; exact (Prod.mk.inj hEq).1; exact hAdj.1
    have hkj : k = j := by rcases h2 with hEq | hAdj; exact (Prod.mk.inj hEq).1; exact hAdj.1
    have hij : i = j := hki.symm.trans hkj
    subst hij
    have hxy : x ≠ y := fun h => hne (Prod.ext rfl h)
    apply hP x hx' y hy' hxy z
    constructor
    · rcases h1 with hEq | hAdj; exact Or.inl (Prod.mk.inj hEq).2; exact Or.inr hAdj.2
    · rcases h2 with hEq | hAdj; exact Or.inl (Prod.mk.inj hEq).2; exact Or.inr hAdj.2

lemma domNum_cartesianProduct_disjointCopies (m : ℕ) (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] :
    domNum (cartesianProduct (disjointCopies m G) H) = m * domNum (cartesianProduct G H) := by
  let e : (Fin m × V) × W ≃ Fin m × (V × W) := Equiv.prodAssoc (Fin m) V W
  have he : ∀ x y, (cartesianProduct (disjointCopies m G) H).Adj x y ↔
      (disjointCopies m (cartesianProduct G H)).Adj (e x) (e y) := by
    intro ⟨⟨i, v⟩, w⟩ ⟨⟨j, v'⟩, w'⟩
    simp only [cartesianProduct, disjointCopies, e, Equiv.prodAssoc_apply]
    constructor
    · rintro (⟨⟨hij, hG⟩, hW⟩ | ⟨hEq, hH⟩)
      · exact ⟨hij, Or.inl ⟨hG, hW⟩⟩
      · obtain ⟨hij, hv⟩ := Prod.mk.inj hEq
        exact ⟨hij, Or.inr ⟨hv, hH⟩⟩
    · rintro ⟨hij, (⟨hG, hW⟩ | ⟨hv, hH⟩)⟩
      · exact Or.inl ⟨⟨hij, hG⟩, hW⟩
      · exact Or.inr ⟨Prod.ext hij hv, hH⟩
  have hEq : domNum (cartesianProduct (disjointCopies m G) H) =
      domNum (disjointCopies m (cartesianProduct G H)) := by
    apply le_antisymm
    · obtain ⟨S, hScard, hS⟩ := exists_min_dominating (disjointCopies m (cartesianProduct G H))
      let S' := S.image e.symm
      have hc : S'.card = S.card := Finset.card_image_of_injective S e.symm.injective
      rw [← hScard, ← hc]
      apply domNum_le
      intro x _
      obtain ⟨s, hs, hxs⟩ := hS (e x) (Set.mem_univ _)
      refine ⟨e.symm s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
      rcases hxs with hE | hA
      · left; exact e.injective (by simpa using hE)
      · right; exact (he _ _).mpr (by simpa using hA)
    · obtain ⟨S, hScard, hS⟩ := exists_min_dominating (cartesianProduct (disjointCopies m G) H)
      let S' := S.image e
      have hc : S'.card = S.card := Finset.card_image_of_injective S e.injective
      rw [← hScard, ← hc]
      apply domNum_le
      intro y _
      obtain ⟨s, hs, hys⟩ := hS (e.symm y) (Set.mem_univ _)
      refine ⟨e s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
      rcases hys with hE | hA
      · left; exact e.symm.injective (by simpa using hE)
      · right; exact (he _ _).mp (by simpa using hA)
  rw [hEq, domNum_disjointCopies]

/-- Lemma 2.1 (`lem:padding`): if `γ(G □ H) ≤ (u₀ / v₀) γ(G) γ(H)` with `0 < u₀ < v₀`,
    then `G' □ H` (with `G' = disjointCopies v₀ G`, preserving both packing ratios) admits a
    dominating set `D` of normalized cardinality **exactly** `u₀ / v₀`. -/
theorem exists_exact_density_dominating
    {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {u₀ v₀ : ℕ} (hu₀ : 0 < u₀) (huv : u₀ < v₀)
    (hle : (domNum (cartesianProduct G H) : ℚ) ≤
      ((u₀ : ℚ) / (v₀ : ℚ)) * (domNum G : ℚ) * (domNum H : ℚ)) :
    let G' := disjointCopies v₀ G
    domNum G' = v₀ * domNum G ∧
    packingNum G' = v₀ * packingNum G ∧
    ∃ D : Finset ((Fin v₀ × V) × W),
      IsDominatingSet (cartesianProduct G' H) (D : Set _) ∧
      D.card = u₀ * domNum G * domNum H := by
  intro G'
  have hv₀ : 0 < v₀ := lt_trans hu₀ huv
  refine ⟨domNum_disjointCopies v₀ G, packingNum_disjointCopies v₀ G, ?_⟩
  obtain ⟨D₀, hD₀card, hD₀dom⟩ := exists_min_dominating (cartesianProduct G' H)
  have hD₀_le : D₀.card ≤ u₀ * domNum G * domNum H := by
    rw [hD₀card, domNum_cartesianProduct_disjointCopies]
    have hv₀Q : (0 : ℚ) < (v₀ : ℚ) := Nat.cast_pos.mpr hv₀
    have hmul : (v₀ : ℚ) * (domNum (cartesianProduct G H) : ℚ) ≤
        (u₀ : ℚ) * (domNum G : ℚ) * (domNum H : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_left hle hv₀Q.le
      have hv₀ne : (v₀ : ℚ) ≠ 0 := hv₀Q.ne'
      calc
        (v₀ : ℚ) * (domNum (cartesianProduct G H) : ℚ)
            ≤ (v₀ : ℚ) * (((u₀ : ℚ) / (v₀ : ℚ)) * (domNum G : ℚ) * (domNum H : ℚ)) := h1
        _ = (u₀ : ℚ) * (domNum G : ℚ) * (domNum H : ℚ) := by field_simp [hv₀ne]
    exact_mod_cast hmul
  have htarget_le_univ : u₀ * domNum G * domNum H ≤ Fintype.card ((Fin v₀ × V) × W) := by
    have h1 : u₀ * domNum G * domNum H ≤ v₀ * domNum G * domNum H := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ huv.le)
    have h2 : v₀ * domNum G * domNum H ≤ v₀ * Fintype.card V * Fintype.card W := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left v₀ (domNum_le_card G)) (domNum_le_card H)
    have h3 : Fintype.card ((Fin v₀ × V) × W) = v₀ * Fintype.card V * Fintype.card W := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_superset_card_eq hD₀_le htarget_le_univ
  refine ⟨D, ?_, hDcard⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hD₀dom x hx
  exact ⟨s, hDsub hs, hxs⟩

end Vizing73
