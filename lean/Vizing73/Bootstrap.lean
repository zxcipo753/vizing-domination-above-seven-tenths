module

public import Vizing73.Transfer

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}
variable {g s a b h z M : ℚ}

def bonus (s a b z u v : ℚ) : ℚ :=
  max (a*(2-2*u-v)-b) (max (z*(1-u-v)) (z*(s-3*u-v)))

def extra (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop) (g : ℚ) (x : V) :=
  max 0 (2-2*load H d x-adjacentLoad G H d x-initial g)

variable [Nonempty V] [Nonempty W]

theorem first_payment (hd : Board G H d) (dg : unweighted G ≤ 3-g)
    (hg : 3/2 ≤ g) (hg' : g ≤ 3) : Affordable G H d g (2*g) := by
  have hg0 : 0 < 2*g := by linarith
  intro R hr
  apply le_trans _ (basic_packing hd.swap dg (by linarith) R hr)
  apply sum_le_sum
  intro y _
  obtain ⟨h0,h1⟩ := price_lower hd.swap.covers dg hg' y
  unfold pay
  rcases min_choice (1 : ℚ) (5*load G (Function.swap d) y / (2*g)) with he | he
  · rw [he]
    linarith
  · rw [he,mul_div_cancel₀ _ hg0.ne']
    exact h1

theorem improved_packing (hd : Board G H d) (dg : unweighted G ≤ 3-g)
    (ds : unweighted H ≤ 3-s) (hg : 3/2 ≤ g) (hg' : g ≤ 3) (hs : 3/2 ≤ s)
    (R : Finset V) (hr : IsPacking G R) :
    (∑ x ∈ R, (packingPrice G H d s x + extra G H d g x)) ≤
      gamma G * (3-s-slack) := by
  let p := partitionOf G R
  have hg0 : 0 < 2*g := by linarith
  have h0 := base_partition hd ds R p
  rw [packing_score hr] at h0
  simp only [add_zero] at h0
  have h1 := pay_bound hd (by linarith : 0 ≤ g) hg0 (first_payment hd dg hg hg') R p
  have h2 : 365/100/(2*g) ≤ s := (div_le_iff₀ hg0).mpr (by nlinarith)
  have h3 : 0 ≤ 3-g-slack := by
    unfold slack
    linarith [cost_floor hd.swap]
  have he (x : V) : extra G H d g x ≤ max 0 (2*g/(2*g) *
      (2-2*load H d x-adjacentLoad G H d x+repeatLoad G H d x) - (3-g-slack)/(2*g)) := by
    unfold extra initial
    rw [max_eq_right h3, div_self hg0.ne',one_mul]
    exact max_le_max le_rfl (by linarith [repeat_nonneg G H d x])
  rw [sum_add_distrib]
  have h4 := (sum_le_sum (s := R) fun x _ => he x).trans h1
  have h5 : slack ≤ 2/25 := by norm_num [slack]
  linarith only [h0,h4,mul_le_mul_of_nonneg_right h2 p.delta_range.1,
    mul_le_mul_of_nonneg_left h5 (gamma_pos G).le]

theorem second_payment (hd : Board G H d) (dg : unweighted G ≤ 3-g)
    (ds : unweighted H ≤ 3-s) (tr : Transfer g s h a b M) :
    Affordable G H d g (2*g/a) := by
  intro R hr
  have ha := tr.slope
  have hg := tr.gmin
  have hc : 0 < 2*g/a := div_pos (by linarith) (by linarith)
  apply le_trans _ (improved_packing hd.swap ds dg tr.smin tr.smax hg R hr)
  apply sum_le_sum
  intro y _
  obtain ⟨_,h1⟩ := price_lower hd.swap.covers dg tr.gmax y
  have h2 : 1 ≤ load G (Function.swap d) y + adjacentLoad H G (Function.swap d) y := by
    have hu := (local_bounds hd.swap.covers y).1
    linarith [repeat_nonneg H G (Function.swap d) y]
  unfold pay extra
  rcases min_choice (1 : ℚ) (5*load G (Function.swap d) y / (2*g/a)) with he | he
  · rw [he]
    unfold packingPrice
    linarith [tr.packing,le_max_right (0 : ℚ)
      (2-2*load G (Function.swap d) y-adjacentLoad H G (Function.swap d) y-initial s)]
  · rw [he,mul_div_cancel₀ _ hc.ne']
    exact h1.trans (le_add_of_nonneg_right (le_max_left _ _))

theorem transferred_upper (hd : Board G H d) (dg : unweighted G ≤ 3-g)
    (ds : unweighted H ≤ 3-s) (tr : Transfer g s h a b M)
    {w : W → ℚ} (hw : Caps G (Function.swap d) w z M)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ M) (P : Finset V) :
    score G H d (fun x => bonus s a b z (load H d x) (adjacentLoad G H d x)) h P ≤
      gamma G * (intercept H w h - 2/25 + refund H G (Function.swap d) w) := by
  let p := partitionOf G P
  have ha := tr.slope
  have hg := tr.gmin
  have hg0 : 0 < 2*g := by linarith
  have ha0 : 0 < a := by linarith
  have hc := div_pos hg0 ha0
  have h0 := weighted_partition_inequality hd.covers hd.sparse p h hw hz hz' hm
  have h1 := pay_bound hd (by linarith : 0 ≤ g) hc (second_payment hd dg ds tr) P p
  have h2 : 365/100/(2*g/a) ≤ h-73/100*M := (div_le_iff₀ hc).mpr (by linarith [tr.payment])
  have h3 : 0 ≤ 3-g-slack := by unfold slack; linarith [cost_floor hd.swap]
  have hb : (3-g-slack)/(2*g/a) ≤ b := by
    calc
      _ = a * initial g := by
        unfold initial
        rw [max_eq_right h3]
        field_simp
      _ ≤ b := tr.offset
  have he : 2*g/(2*g/a) = a := by field_simp
  have hp (x : V) : bonus s a b z (load H d x) (adjacentLoad G H d x) +
      z*repeatLoad G H d x ≤ max 0 (2*g/(2*g/a) *
        (2-2*load H d x-adjacentLoad G H d x+repeatLoad G H d x)-(3-g-slack)/(2*g/a)) := by
    rw [he, ← le_sub_iff_add_le]
    unfold bonus
    obtain ⟨hl,hr⟩ := local_bounds hd.covers x
    apply max_le
    · rw [le_sub_iff_add_le]
      apply le_trans _ (le_max_right _ _)
      linarith only [hb,mul_le_mul_of_nonneg_right (show z ≤ a by linarith)
        (repeat_nonneg G H d x)]
    · apply max_le
      · linarith [mul_le_mul_of_nonneg_left hl hz, le_max_left (0 : ℚ)
          (a*(2-2*load H d x-adjacentLoad G H d x+repeatLoad G H d x)-(3-g-slack)/(2*g/a))]
      · have hb' : repeatLoad G H d x ≤ 3*load H d x + adjacentLoad G H d x-s := by
          linarith
        linarith [mul_le_mul_of_nonneg_left hb' hz, le_max_left (0 : ℚ)
          (a*(2-2*load H d x-adjacentLoad G H d x+repeatLoad G H d x)-(3-g-slack)/(2*g/a))]
  have h4 := (sum_le_sum (s := P) fun x _ => hp x).trans h1
  rw [sum_add_distrib,← mul_sum] at h4
  simp only [score,sum_const_zero,add_zero] at h0 ⊢
  linarith only [h0,h4,mul_le_mul_of_nonneg_right h2 p.delta_range.1]

end

end Vizing73
