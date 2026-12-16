module

public import Vizing73.WeightedPartition

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

def slack : ℚ := 79990/1000000
def initial (s : ℚ) := max 0 (3-s-slack) / (2*s)

structure Transfer (g s h a b M : ℚ) : Prop where
  gmin : 3/2 ≤ g
  gmax : g ≤ 3
  smin : 3/2 ≤ s
  smax : s ≤ 3
  between : s ≤ h
  slope : 1 ≤ a
  offset : a * initial g ≤ b
  packing : 3*g-4+initial s ≤ 2*g/a
  payment : 365/100 ≤ (2*g/a)*(h-73/100*M)

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}

def packingPrice (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (s : ℚ) (x : V) :=
  3*(load H d x + adjacentLoad G H d x) + load H d x - s

def pay (G : SimpleGraph V) (d : V → W → Prop) (C : ℚ) (y : W) :=
  min 1 (5 * load G (Function.swap d) y / C)

variable [Nonempty V] [Nonempty W]

structure Board (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop) : Prop where
  covers : CoversBoard G H d
  sparse : mass d univ ≤ 73/100 * gamma G * gamma H

omit [Nonempty V] [Nonempty W] in
theorem Board.swap (h : Board G H d) : Board H G (Function.swap d) := by
  refine ⟨h.covers.flip,?_⟩
  rw [← mass_swap]
  linarith [h.sparse]

theorem base_partition (hd : Board G H d) {s : ℚ} (hs : unweighted H ≤ 3-s)
    (P : Finset V) (p : Parts G P) :
    score G H d (fun _ => 0) s P + (∑ y, p.spare H d y) / gamma H +
      s*p.delta ≤ gamma G*(3-s-2/25) := by
  have hw : Caps G (Function.swap d) (fun _ => 0) 0 0 := by simp [Caps]
  have e : intercept H (fun _ => 0) s = 3-s := max_eq_right hs
  simpa [e,refund,loss] using weighted_partition_inequality hd.covers hd.sparse p s hw
    (le_refl _) (by norm_num) (le_refl _)

theorem cost_floor (hd : Board G H d) : 2/25 ≤ unweighted H := by
  let p := partitionOf G ∅
  have h := base_partition hd (s := 3-unweighted H) (by linarith) ∅ p
  have he : p.delta = 0 := le_antisymm (by simpa [size] using p.delta_range.2) p.delta_range.1
  have hn : 0 ≤ (∑ y, p.spare H d y) / gamma H :=
    div_nonneg (sum_nonneg fun y _ => p.spare_nonneg hd.covers y) (gamma_pos H).le
  have e : score G H d (fun _ => 0) (3-unweighted H) ∅ = 0 := by
    simp [score,closedNbhdSet,mass,size]
  rw [he,e] at h
  apply le_of_mul_le_mul_left _ (gamma_pos G)
  linarith

omit [Nonempty V] [Nonempty W] in
theorem packing_score {P : Finset V} (hp : IsPacking G P) (H : SimpleGraph W)
    (d : V → W → Prop) (s : ℚ) (c : V → ℚ) :
    score G H d c s P = ∑ g ∈ P, (packingPrice G H d s g + c g) := by
  have he (x : V) : load H d x + adjacentLoad G H d x =
      mass d (closedNbhd G x) / gamma H := by
    rw [mass_closed, add_div]
    exact congrArg (load H d x + ·) (mass_load H d (openNbhd G x))
  unfold score packingPrice
  simp_rw [he]
  rw [mass_packing hp,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← sum_div,mass_load,sum_const,nsmul_eq_mul]
  unfold size
  ring

theorem basic_packing (hd : Board G H d) {s : ℚ} (hs : unweighted H ≤ 3-s) (hs' : 0 ≤ s)
    (R : Finset V) (hr : IsPacking G R) :
    (∑ g ∈ R, packingPrice G H d s g) ≤ gamma G * (3-s-slack) := by
  let p := partitionOf G R
  have h := base_partition hd hs R p
  rw [packing_score hr] at h
  simp only [add_zero] at h
  have ha : 0 ≤ (∑ y, p.spare H d y) / gamma H :=
    div_nonneg (sum_nonneg fun y _ => p.spare_nonneg hd.covers y) (gamma_pos H).le
  unfold slack
  linarith [mul_nonneg hs' p.delta_range.1,gamma_pos G]

omit [Nonempty V] in
theorem price_lower (hd : CoversBoard G H d) {s : ℚ} (hs : unweighted H ≤ 3-s)
    (hs' : s ≤ 3) (x : V) :
    0 ≤ packingPrice G H d s x ∧ 2*s-5*load H d x ≤ packingPrice G H d s x := by
  obtain ⟨ha,hb⟩ := local_bounds hd x
  unfold packingPrice
  constructor <;> linarith [repeat_nonneg G H d x,load_nonneg H d x]

omit [Nonempty V] [Nonempty W] [Fintype W] in
theorem pay_nonneg (G : SimpleGraph V) (d : V → W → Prop) {C : ℚ} (hc : 0 < C) (y : W) :
    0 ≤ pay G d C y :=
  le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) (load_nonneg _ _ _)) hc.le)

-- One application with C = 2g gives the bootstrap. The second uses C = 2g/a.
def Affordable (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (g C : ℚ) : Prop :=
  ∀ R : Finset W, IsPacking H R →
    (∑ y ∈ R, (2*g-C*pay G d C y)) ≤ gamma H * (3-g-slack)

theorem pay_bound (hd : Board G H d) {g C : ℚ} (hg0 : 0 ≤ g) (hc : 0 < C)
    (budget : Affordable G H d g C) (P : Finset V) (p : Parts G P) :
    (∑ x ∈ P, max 0 ((2*g/C)*(2-2*load H d x-adjacentLoad G H d x+
        repeatLoad G H d x) - (3-g-slack)/C)) ≤
      (∑ y, p.spare H d y) / gamma H + (365/100/C) * p.delta := by
  choose R hmiss hpack hsize hclean using clean_incidence hd.covers
  let I := fun y => P.filter fun x => y ∈ R x
  have hl := gamma_pos H
  have hpt (x : V) :
      max 0 ((2*g/C)*(2-2*load H d x-adjacentLoad G H d x+
        repeatLoad G H d x) - (3-g-slack)/C) ≤ (∑ y ∈ R x, pay G d C y) / gamma H := by
    apply max_le (div_nonneg (sum_nonneg fun y _ => pay_nonneg G d hc y) hl.le)
    have hr := budget _ (hpack x)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hr
    have ha : 2*gamma H ≤ size (row d x) + size (occupied G d x) + size (R x) := by
      exact_mod_cast hsize x
    have hg : 0 ≤ 2*g := by linarith
    unfold adjacentLoad load repeatLoad
    rw [mass_closed]
    have ho : (∑ z ∈ openNbhd G x, size (row d z) / gamma H) =
        mass d (openNbhd G x) / gamma H := (sum_div ..).symm
    rw [ho]
    change size (R x) * (2*g) - C*(∑ y ∈ R x, pay G d C y) ≤ gamma H*(3-g-slack) at hr
    field_simp
    linarith only [hr,mul_le_mul_of_nonneg_left ha hg]
  have hcol (y : W) :
      pay G d C y * size (I y) ≤ p.spare H d y +
        (5/C * load G (Function.swap d) y)*p.delta := by
    have hi : I y ⊆ P \ column d y := by
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hx,fun he => mem_miss.mp (hmiss x hy)
        (self_covered (mem_row.mpr (mem_column.mp he)))⟩
    have h1 := p.replacement hd.covers y (I y) hi
      (fun x hx => hclean x y (mem_filter.mp hx).2)
    have h2 := mul_le_mul_of_nonneg_left h1 (pay_nonneg G d hc y)
    have h3 : pay G d C y ≤ 5/C * load G (Function.swap d) y := by
      rw [div_mul_eq_mul_div]
      exact min_le_right _ _
    linarith only [h2,mul_le_mul_of_nonneg_right h3 p.delta_range.1,
      mul_le_mul_of_nonneg_right (show pay G d C y ≤ 1 from min_le_left _ _)
        (p.spare_nonneg hd.covers y)]
  have ha := sum_le_sum (s := P) fun x _ => hpt x
  rw [← sum_div,sum_sizes] at ha
  have hb := sum_le_sum (s := univ) fun y _ => hcol y
  rw [sum_add_distrib,← sum_mul,← mul_sum,mass_load,← mass_swap] at hb
  have htot : mass d univ / gamma G ≤ 73/100 * gamma H :=
    (div_le_iff₀ (gamma_pos G)).mpr (by linarith [hd.sparse])
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot
    (show 0 ≤ 5/C by positivity)) p.delta_range.1
  apply ha.trans
  apply (div_le_iff₀ hl).mpr
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  dsimp only [I] at hb
  simp only [div_eq_mul_inv] at hb ht ⊢
  linarith only [hb,ht]

end

end Vizing73
