module

public import Vizing73.GraphCore

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

abbrev need (U : Finset V) : ℕ := domNumSubset G (U : Set V)
abbrev size {α : Type} (U : Finset α) : ℚ := U.card
abbrev gamma : ℚ := domNum G

def limited (i : ℕ) (U : Finset V) : Prop :=
  ∀ z, (U ∩ closedNbhd G z).card ≤ i

def cost (U : Finset V) : ℚ := 3 * (need G U : ℚ) - size U

def weightedCost (w : V → ℚ) (U : Finset V) : ℚ :=
  cost G U - ∑ v ∈ closedNbhdSet G U, w v

def peak {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) : ℚ :=
  univ.sup' univ_nonempty f

theorem le_peak {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) (a : α) :
    f a ≤ peak f := le_sup' f (mem_univ a)

theorem peak_le {α : Type} [Fintype α] [Nonempty α] {f : α → ℚ} {b : ℚ}
    (h : ∀ a, f a ≤ b) : peak f ≤ b := sup'_le _ _ (fun a _ => h a)

def ratio (w : V → ℚ) : ℚ := peak (weightedCost G w) / gamma G
def unweighted : ℚ := ratio G (fun _ => 0)

theorem gamma_pos [Nonempty V] : 0 < gamma G := by exact_mod_cast domNum_pos G

theorem cost_le [Nonempty V] (U : Finset V) :
    cost G U ≤ unweighted G * gamma G := by
  rw [unweighted, ratio, div_mul_cancel₀ _ (gamma_pos G).ne']
  simpa [weightedCost] using le_peak (weightedCost G (fun _ => 0)) U

theorem ratio_nonneg (w : V → ℚ) : 0 ≤ ratio G w := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  have h := le_peak (weightedCost G w) ∅
  simpa [weightedCost, cost, need, size, closedNbhdSet, domNumSubset_empty] using h

theorem need_subadd {A B C : Finset V} (h : A ⊆ B ∪ C) :
    need G A ≤ need G B + need G C := by
  apply le_trans _ (domNumSubset_union_le G (B : Set V) (C : Set V))
  apply domNumSubset_mono
  intro v hv
  exact mem_union.mp (h hv)

theorem need_le_of_subset {A B : Finset V} (h : A ⊆ B) : need G A ≤ need G B :=
  domNumSubset_mono (show (A : Set V) ⊆ (B : Set V) from h)

theorem need_one {U : Finset V} {z : V} (hz : U ⊆ closedNbhd G z) : need G U ≤ 1 := by
  have h : IsDominating G (↑({z} : Finset V)) U := by
    intro u hu
    refine ⟨z,mem_singleton_self _,?_⟩
    exact (mem_closedNbhd.mp (hz hu)).imp Eq.symm id
  simpa [need] using domNumSubset_le h

-- Removing all targets in one block also works when more than three are present.
theorem remove_block (A : Finset V) (z : V) :
    need G A ≤ need G (A \ (A ∩ closedNbhd G z)) + 1 := by
  have h : A ⊆ (A \ (A ∩ closedNbhd G z)) ∪ (A ∩ closedNbhd G z) := by
    intro v hv
    by_cases h' : v ∈ A ∩ closedNbhd G z
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h'⟩)
  exact (need_subadd G h).trans (Nat.add_le_add_left (need_one G (inter_subset_right)) _)

theorem trim (i : ℕ) (A : Finset V) :
    ∃ B ⊆ A, limited G i B ∧ (i+1) * need G A + B.card ≤ (i+1) * need G B + A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : limited G i A
    · exact ⟨A,Subset.rfl,h,le_rfl⟩
    unfold limited at h
    push Not at h
    obtain ⟨z,hz⟩ := h
    let R := A ∩ closedNbhd G z
    have hs : R ⊆ A := inter_subset_left
    have hc := card_sdiff_add_card_eq_card hs
    change i < R.card at hz
    have ht : A \ R ⊂ A := ⟨sdiff_subset, by
      intro hsub
      have := card_le_card hsub
      omega⟩
    obtain ⟨B,hB,hlim,hcost⟩ := ih _ ht
    refine ⟨B,hB.trans (sdiff_subset),hlim,?_⟩
    have hr : need G A ≤ need G (A \ R) + 1 := remove_block G A z
    have hm := Nat.mul_le_mul_left (i+1) hr
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

theorem limited_one_iff (U : Finset V) :
    limited G 1 U ↔ IsPacking G U := by
  constructor
  · intro h x hx y hy hxy z ha
    have hx' : x ∈ U ∩ closedNbhd G z := mem_inter.mpr
      ⟨hx,mem_closedNbhd.mpr (ha.1.imp Eq.symm id)⟩
    have hy' : y ∈ U ∩ closedNbhd G z :=
      mem_inter.mpr ⟨hy,mem_closedNbhd.mpr (ha.2.imp Eq.symm id)⟩
    exact hxy (card_le_one_iff.mp (h z) hx' hy')
  · intro h z
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hxz⟩ := mem_inter.mp hx
    obtain ⟨hy,hyz⟩ := mem_inter.mp hy
    by_contra hxy
    exact h x hx y hy hxy z ⟨(mem_closedNbhd.mp hxz).imp Eq.symm id,
      (mem_closedNbhd.mp hyz).imp Eq.symm id⟩

theorem pairing (A : Finset V) :
    ∃ R ⊆ A, IsPacking G R ∧ 2 * need G A ≤ A.card + R.card := by
  obtain ⟨R,hR,hlim,hc⟩ := trim G 1 A
  have hr : need G R ≤ R.card := domNumSubset_le_card G R
  exact ⟨R,hR,(limited_one_iff G R).mp hlim,by omega⟩

theorem common_centers (A : Finset V) :
    ∃ Z ⊆ A, ∃ R ⊆ Z, limited G 2 Z ∧ IsPacking G R ∧
      6 * need G A ≤ 2*A.card + Z.card + 3*R.card := by
  obtain ⟨Z,hZ,hl,hc⟩ := trim G 2 A
  obtain ⟨R,hR,hp,hr⟩ := pairing G Z
  exact ⟨Z,hZ,R,hR,hl,hp,by omega⟩

theorem independent_cover (A : Finset V) :
    ∃ I ⊆ A, (∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) ∧ IsDominating G I A := by
  let ok := fun I : Finset V => ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y
  have hn : (A.powerset.filter ok).Nonempty := ⟨∅,by simp [ok]⟩
  obtain ⟨I,hI,hm⟩ := exists_max_image _ card hn
  obtain ⟨hs,hi⟩ := mem_filter.mp hI
  have his := mem_powerset.mp hs
  refine ⟨I,his,hi,?_⟩
  intro v hv
  by_contra h
  have hvI : v ∉ I := fun hv' => h ⟨v,hv',Or.inl rfl⟩
  have he : ∀ x ∈ I, ¬G.Adj x v := fun x hx e => h ⟨x,hx,Or.inr e⟩
  have hok : ok (insert v I) := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | hx'
    · rcases mem_insert.mp hy with rfl | hy'
      · exact e.ne rfl
      · exact he _ hy' e.symm
    · rcases mem_insert.mp hy with rfl | hy'
      · exact he _ hx' e
      · exact hi _ hx' _ hy' e
  have hc := hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv his),hok⟩)
  rw [card_insert_of_notMem hvI] at hc
  omega

-- In the nonisolated part both a maximal independent set and its complement dominate.
theorem isolated_packing (A E : Finset V) (ha : A ⊆ E) :
    ∃ R ⊆ A, IsPacking G R ∧ (∀ x ∈ R, ∀ y ∈ E, ¬G.Adj y x) ∧
      2 * need G A ≤ E.card + R.card := by
  let B := E.filter fun x => ∃ y ∈ E, G.Adj y x
  have hb : B ⊆ E := filter_subset _ _
  obtain ⟨I,hi,hind,hdom⟩ := independent_cover G B
  have hd : IsDominating G (↑(B \ I)) B := by
    intro x hx
    by_cases h : x ∈ I
    · obtain ⟨y,hy,e⟩ := (mem_filter.mp (hi h)).2
      have hyb : y ∈ B := mem_filter.mpr ⟨hy,_,hb (hi h),e.symm⟩
      exact ⟨y,mem_sdiff.mpr ⟨hyb,fun h' => hind _ h' _ h e⟩,Or.inr e⟩
    · exact ⟨x,mem_sdiff.mpr ⟨hx,h⟩,Or.inl rfl⟩
  have h1 : need G B ≤ I.card := domNumSubset_le hdom
  have h2 : need G B ≤ (B \ I).card := domNumSubset_le hd
  have h3 := card_sdiff_add_card_eq_card hi
  obtain ⟨R,hr,hp,hc⟩ := pairing G (A \ B)
  have hs : A ⊆ B ∪ (A \ B) := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have ht : A \ B ⊆ E \ B := fun _ h =>
    mem_sdiff.mpr ⟨ha (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have h4 := need_subadd G hs
  have h5 := card_le_card ht
  have h6 := card_sdiff_add_card_eq_card hb
  refine ⟨R,hr.trans sdiff_subset,hp,?_,by omega⟩
  intro x hx y hy e
  obtain ⟨hxa,hxb⟩ := mem_sdiff.mp (hr hx)
  exact hxb (mem_filter.mpr ⟨ha hxa,y,hy,e⟩)

end

end Vizing73
