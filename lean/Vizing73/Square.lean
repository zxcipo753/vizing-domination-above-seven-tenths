module

public import Vizing73.Range

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def Sparse (G : SimpleGraph V) (H : SimpleGraph W) (U : Finset (V × W)) :=
  IsDominatingSet (cartesianProduct G H) U ∧ size U ≤ 73/100 * gamma G * gamma H

theorem Sparse.swap {U : Finset (V × W)} (h : Sparse G H U) :
    Sparse H G (U.image Prod.swap) := by
  constructor
  · intro ⟨w,v⟩ _
    obtain ⟨⟨x,y⟩,hz,he⟩ := h.1 (v,w) trivial
    refine ⟨(y,x),mem_image.mpr ⟨(x,y),hz,rfl⟩,?_⟩
    rcases he with he | he
    · cases he
      exact Or.inl rfl
    · right
      change (G.Adj x v ∧ y = w) ∨ (x = v ∧ H.Adj y w) at he
      rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact Or.inr ⟨hy,hx⟩
      · exact Or.inl ⟨hy,hx⟩
  · have e : size (U.image Prod.swap) = size U := by
      unfold size
      rw [card_image_of_injective _ Prod.swap_injective]
    rw [e]
    linarith [h.2]

variable [Nonempty V] [Nonempty W] {U : Finset (V × W)}

omit [Nonempty V] [Nonempty W] in
theorem packing_separation (h : Sparse G H U) :
    gamma H * packingNum G ≤ gamma G * packingNum H + 19/100 * gamma G * gamma H := by
  obtain ⟨P,hP,hp⟩ := exists_max_packing G
  have hr := partition_range (board_of_dominating h.1) hp
  rw [mass_of_finset, show size P = (packingNum G : ℚ) by unfold size; rw [hP]] at hr
  linarith [h.2]

theorem packing_cap (h : Sparse G H U) : (packingNum G : ℚ) < 58/100 * gamma G := by
  obtain ⟨P,hP,hp⟩ := exists_max_packing G
  obtain ⟨Q,hQ,hq⟩ := exists_max_packing H
  have hr := reservation U h.1 hp ((limited_one_iff H Q).mpr hq)
  rw [hP,hQ,one_mul,one_mul] at hr
  have hc : gamma G * packingNum H + (packingNum G : ℚ) * gamma H ≤
      size U + (packingNum G : ℚ) * packingNum H := by exact_mod_cast hr
  have hk := gamma_pos G
  have hl := gamma_pos H
  by_contra! hbad
  have hh : 39/100 * gamma H ≤ (packingNum H : ℚ) := by
    apply le_of_mul_le_mul_left _ hk
    linarith [packing_separation h, mul_le_mul_of_nonneg_left hbad hl.le]
  have hp' : (packingNum G : ℚ) ≤ gamma G := by exact_mod_cast packingNum_le_domNum G
  linarith only [hc,h.2,mul_pos hk hl,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_right hbad hl.le]

omit [Nonempty V] [Nonempty W] in
theorem limited_range (h : Sparse G H U) {Z : Finset V} (hz : limited G 2 Z)
    {P : Finset W} (hp : IsPacking H P) :
    size Z * gamma H + 2 * size P * gamma G ≤
      146/100 * gamma G * gamma H + size P * size Z := by
  have hr := reservation _ h.swap.1 hp hz
  have hc : gamma H * size Z + 2 * (size P * gamma G) ≤
      2 * size (U.image Prod.swap) + size P * size Z := by exact_mod_cast hr
  linarith [h.swap.2]

theorem square_range (h : Sparse G H U) : unweighted G ≤ 3/2 := by
  have hk := gamma_pos G
  have hl := gamma_pos H
  unfold unweighted ratio
  apply (div_le_iff₀ hk).mpr
  apply peak_le
  intro A
  obtain ⟨Z,_,R,_,hz,hp,hc⟩ := common_centers G A
  have ht : 6 * (need G A : ℚ) ≤ 2*size A + size Z + 3*size R := by exact_mod_cast hc
  have hr : size R ≤ (packingNum G : ℚ) := by exact_mod_cast card_le_packingNum hp
  have he : IsPacking H (↑(∅ : Finset W)) := by simp [IsPacking]
  have hm : size Z ≤ 146/100 * gamma G := by
    apply le_of_mul_le_mul_right _ hl
    have h' := limited_range h hz he
    rw [show size (∅ : Finset W) = 0 by simp [size]] at h'
    linarith
  simp only [weightedCost, cost, sum_const_zero, sub_zero]
  by_cases hf : (packingNum G : ℚ) ≤ 51/100 * gamma G
  · linarith
  obtain ⟨P,hP,hp'⟩ := exists_max_packing H
  have ha := limited_range h hz hp'
  rw [show size P = (packingNum H : ℚ) by unfold size; rw [hP]] at ha
  have hq : 32/100 * gamma H ≤ (packingNum H : ℚ) := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [packing_separation h,mul_lt_mul_of_pos_left (lt_of_not_ge hf) hl]
  have hZ : size Z ≤ 121/100 * gamma G := by
    apply le_of_mul_le_mul_right _ hl
    have hh : 0 ≤ 2 * gamma G - size Z := by linarith
    linarith only [ha,mul_le_mul_of_nonneg_right hq hh,mul_pos hk hl]
  linarith [packing_cap h]

end

end Vizing73
