module

public import Vizing73.Square

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}

def loss (H : SimpleGraph W) (d : V → W → Prop) (w : V → ℚ) (v : V) :=
  max 0 (1-load H d v) * w v

def refund (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop) (w : V → ℚ) :=
  (∑ v, loss H d w v) / gamma G

def intercept (G : SimpleGraph V) (w : V → ℚ) (h : ℚ) := max (ratio G w) (3-h)

def score (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (c : V → ℚ) (h : ℚ) (P : Finset V) : ℚ :=
  3 * (mass d (closedNbhdSet G P) / gamma H) + mass d P / gamma H -
    h * size P + ∑ v ∈ P, c v

def Caps (H : SimpleGraph W) (d : V → W → Prop) (w : V → ℚ) (z M : ℚ) : Prop :=
  ∀ v, 0 ≤ w v ∧ w v ≤ z ∧ w v ≤ M * load H d v

def excess (G : SimpleGraph V) (d : V → W → Prop) (P : Finset V) (h : W) :=
  max 0 (size (column d h ∩ closedNbhdSet G P) - size P)

theorem excess_bound (G : SimpleGraph V) (d : V → W → Prop) (P : Finset V) :
    (∑ h, excess G d P h) ≤ ∑ g ∈ P, (mass d (closedNbhd G g) - size (occupied G d g)) := by
  let b := fun (g : V) (h : W) => size (column d h ∩ closedNbhd G g)
  let a := fun (g : V) (h : W) => if h ∈ occupied G d g then (1 : ℚ) else 0
  have h1 : ∀ h, excess G d P h ≤ ∑ g ∈ P, (b g h - a g h) := by
    intro h
    apply max_le
    · apply sum_nonneg
      intro g _
      apply sub_nonneg.mpr
      unfold a
      split
      next hv =>
        obtain ⟨x,hx,hxh⟩ := mem_biUnion.mp hv
        have hm : x ∈ column d h ∩ closedNbhd G g :=
          mem_inter.mpr ⟨mem_column.mpr (mem_row.mp hxh),hx⟩
        unfold b size
        exact_mod_cast (show 1 ≤ (column d h ∩ closedNbhd G g).card from card_pos.mpr ⟨x,hm⟩)
      next => exact Nat.cast_nonneg _
    · rw [sum_sub_distrib]
      apply sub_le_sub
      · have hs : column d h ∩ closedNbhdSet G P ⊆
            P.biUnion (fun g => column d h ∩ closedNbhd G g) := by
          intro x hx
          obtain ⟨ha,hb⟩ := mem_inter.mp hx
          obtain ⟨g,hg,hxg⟩ := mem_biUnion.mp hb
          exact mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨ha,hxg⟩⟩
        unfold b size
        exact_mod_cast (card_le_card hs).trans card_biUnion_le
      · have ht : ∀ g ∈ P, a g h ≤ 1 := by
          intro g _
          unfold a
          split <;> norm_num
        simpa [size] using sum_le_sum ht
  refine (sum_le_sum (s := univ) fun h _ => h1 h).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  rw [sum_sub_distrib,mass_by_col]
  apply sub_le_sub le_rfl
  simp [a,size]

omit [Fintype V] in
theorem mass_load (H : SimpleGraph W) (d : V → W → Prop) (P : Finset V) :
    (∑ g ∈ P, load H d g) = mass d P / gamma H := by
  simp only [load,mass,sum_div]

theorem column_budget [Nonempty V] {w : W → ℚ} {z M : ℚ} (hw : Caps G (Function.swap d) w z M)
    (hm : 0 ≤ M) (hs : mass d univ ≤ 73/100 * gamma G * gamma H) :
    (∑ h, w h) ≤ 73/100 * M * gamma H := by
  refine (sum_le_sum (s := univ) fun h _ => (hw h).2.2).trans ?_
  rw [← mul_sum,mass_load,← mass_swap]
  have h : mass d univ / gamma G ≤ 73/100 * gamma H :=
    (div_le_iff₀ (gamma_pos G)).mpr (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h hm]

variable {P : Finset V}

theorem Parts.charge_bound [Nonempty V] [Nonempty W] (p : Parts G P)
    {w : W → ℚ} {z M : ℚ} (hw : Caps G (Function.swap d) w z M)
    (hz : 0 ≤ z) (hm : 0 ≤ M) (hs : mass d univ ≤ 73/100 * gamma G * gamma H) :
    (∑ h, w h * size (p.charged H d h)) ≤
      gamma G * (refund H G (Function.swap d) w * gamma H) +
      73/100*M*gamma H*p.delta + z*(∑ h, p.repeats d h) +
      z*(∑ g ∈ P, (mass d (closedNbhd G g) - size (occupied G d g))) := by
  have hk := gamma_pos G
  have hpt (h : W) : w h * size (p.charged H d h) ≤
      gamma G * loss G (Function.swap d) w h + w h * p.delta +
        z * p.repeats d h + z * excess G d P h := by
    have h1 := mul_le_mul_of_nonneg_left (p.absence H d h) (hw h).1
    have h2 : w h * (gamma G - size (column d h)) ≤
        gamma G * loss G (Function.swap d) w h := by
      unfold loss
      have ht := mul_le_mul_of_nonneg_right
        (le_max_right (0 : ℚ) (1-load G (Function.swap d) h)) (hw h).1
      apply le_trans _ (mul_le_mul_of_nonneg_left ht hk.le)
      change w h * (gamma G - size (column d h)) ≤
        gamma G * ((1 - size (column d h) / gamma G) * w h)
      field_simp
      linarith
    have h3 := mul_le_mul_of_nonneg_right (hw h).2.1 (p.repeats_nonneg d h)
    have h4 := mul_le_mul_of_nonneg_right (hw h).2.1
      (show 0 ≤ excess G d P h from le_max_left _ _)
    unfold excess at h4 ⊢
    linarith only [h1,h2,h3,h4]
  have hsum := sum_le_sum (s := univ) (fun h _ => hpt h)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hsum
  rw [refund,div_mul_cancel₀ _ (gamma_pos H).ne']
  linarith only [hsum,mul_le_mul_of_nonneg_right (column_budget hw hm hs) p.delta_range.1,
    mul_le_mul_of_nonneg_left (excess_bound G d P) hz]

theorem Parts.weighted_cover [Nonempty W] (p : Parts G P) (H : SimpleGraph W)
    (d : V → W → Prop) (w : W → ℚ) (h : ℚ) :
    size p.centers * ((3-intercept H w h)*gamma H) ≤
      3 * (∑ i ∈ p.centers, size (p.cols d i)) +
      (∑ i ∈ p.centers, size (p.absent H d i)) +
      ∑ y, w y * size (p.charged H d y) := by
  have hl := gamma_pos H
  have hi (i : V) : (3-intercept H w h)*gamma H ≤
      3*size (p.cols d i) + size (p.absent H d i) +
        ∑ y ∈ closedNbhdSet H (p.absent H d i), w y := by
    have h1 : gamma H ≤ size (p.cols d i) + (need H (p.absent H d i) : ℚ) := by
      exact_mod_cast miss_need H (p.cols d i)
    have h2 := (le_peak (weightedCost H w) (p.absent H d i)).trans
      ((div_le_iff₀ hl).mp (show ratio H w ≤ intercept H w h from le_max_left _ _))
    unfold weightedCost cost at h2
    linarith only [h1,h2]
  have hc := sum_le_sum (s := p.centers) fun i _ => hi i
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_sizes p.centers (fun i => closedNbhdSet H (p.absent H d i)) w] at hc
  exact hc

theorem weighted_partition_inequality [Nonempty V] [Nonempty W]
    (_hd : CoversBoard G H d) (hs : mass d univ ≤ 73/100 * gamma G * gamma H)
    (p : Parts G P) (h : ℚ) {w : W → ℚ} {z M : ℚ}
    (hw : Caps G (Function.swap d) w z M) (hz : 0 ≤ z) (hz' : z ≤ 1) (hm : 0 ≤ M) :
    score G H d (fun _ => 0) h P + (∑ y, p.spare H d y) / gamma H +
      (h-73/100*M)*p.delta - z*(∑ g ∈ P, repeatLoad G H d g) ≤
      gamma G * (intercept H w h - 2/25 + refund H G (Function.swap d) w) := by
  have hl := gamma_pos H
  have h0 := p.weighted_cover H d w h
  have h1 := p.charge_bound (H := H) hw hz hm hs
  have h2 := p.sum_present d
  have h3 := p.sum_missing H d
  have h4 : 0 ≤ (3-z) * (∑ y, p.repeats d y) :=
    mul_nonneg (by linarith) (sum_nonneg fun y _ => p.repeats_nonneg _ y)
  have h5 : 0 ≤ (h-(3-intercept H w h)) * (size P-p.delta) * gamma H := by
    have hi : 3-h ≤ intercept H w h := le_max_right _ _
    exact mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr p.delta_range.2)) hl.le
  simp only [score, sum_const_zero, add_zero, repeatLoad,← sum_div]
  field_simp
  unfold Parts.delta at h1 h5 ⊢
  linarith only [h0,h1,h2,h3,h4,h5,hs]

end

end Vizing73
