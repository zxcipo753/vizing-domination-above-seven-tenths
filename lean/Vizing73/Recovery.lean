module

public import Vizing73.Components
public import Vizing73.LocalSampling
public import Vizing73.Coupling

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}

theorem closed_union (G : SimpleGraph V) {I : Type} (A : Finset I) (U : I → Finset V) :
    closedNbhdSet G (A.biUnion U) = A.biUnion (fun i => closedNbhdSet G (U i)) := by
  ext z
  simp only [closedNbhdSet,mem_biUnion]
  constructor
  · rintro ⟨x,⟨i,hi,hx⟩,hz⟩
    exact ⟨i,hi,x,hx,hz⟩
  · rintro ⟨i,hi,x,hx,hz⟩
    exact ⟨x,⟨i,hi,hx⟩,hz⟩

theorem Separated.sub {I : Type} {A : Finset I} {C P : I → Finset V}
    (h : Separated G A C) (hs : ∀ i ∈ A, P i ⊆ C i) : Separated G A P := by
  intro i hi j hj hne
  exact Disjoint.mono (block_mono (hs i hi)) (block_mono (hs j hj)) (h hi hj hne)

theorem Separated.additive {I : Type} {A : Finset I} {P : I → Finset V}
    (h : Separated G A P) (w t : V → ℚ) :
    (∑ i ∈ A, trial G w t (P i)) = trial G w t (A.biUnion P) := by
  simp only [trial,sum_add_distrib,closed_union, sum_biUnion h.vertices,
    sum_biUnion (show (A : Set I).PairwiseDisjoint (fun i => closedNbhdSet G (P i)) from h)]

theorem sampling_target [Nonempty V] {Y R t b : V → ℚ} {m : ℚ} {r : Draw}
    (h : LocalData G Y R t b m r) (hb : ∀ x, 0 ≤ b x) (A : Finset V) :
    ∃ P ⊆ A, r.t * cost G A ≤ trial G (unionWeight Y R) t P +
      ∑ x ∈ closedNbhdSet G A, b x := by
  obtain ⟨Z,hZ,hlim,hc⟩ := trim G 2 A
  obtain ⟨I,J,C,hC,hsep,hs⟩ := sampling_components G Z hlim
  have hp : ∀ i, ∃ P ⊆ C i, i ∈ J → r.t * componentValue (C i).card ≤
      trial G (unionWeight Y R) t P + ∑ x ∈ C i, b x := by
    intro i
    by_cases hi : i ∈ J
    · have hl : limited G 2 (C i) := fun x =>
        (card_le_card (inter_subset_inter_right (hC i hi))).trans (hlim x)
      obtain ⟨P,hP,hh⟩ := h.component hl
      exact ⟨P,hP,fun _ => hh⟩
    exact ⟨∅,empty_subset _,fun e => (hi e).elim⟩
  choose P hP hh using hp
  have hsub : J.biUnion C ⊆ A := biUnion_subset.mpr fun i hi => (hC _ hi).trans hZ
  have hsub' : J.biUnion P ⊆ A :=
    (biUnion_subset.mpr (fun i hi => (hP i).trans (hC _ hi))).trans hZ
  have h1 : cost G A ≤ ∑ i ∈ J, (componentValue (C i).card : ℚ) := by
    unfold cost
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast (show 3*need G A ≤ A.card + ∑ i ∈ J, componentValue (C i).card by omega)
  have h2 := sum_le_sum (s := J) fun i hi => hh i hi
  rw [← mul_sum,sum_add_distrib,(hsep.sub (fun i _ => hP i)).additive,← sum_biUnion hsep.vertices] at h2
  have h3 : J.biUnion C ⊆ closedNbhdSet G A := fun _ he => self_covered (hsub he)
  refine ⟨_,hsub', (mul_le_mul_of_nonneg_left h1 h.valid.1).trans (h2.trans ?_)⟩
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg h3 (fun i _ _ => hb i)) _

theorem recover_weights {Y t L : V → ℚ} (hy : ∀ x, 0 ≤ Y x)
    (he : ∀ x, L x ≤ max 0 (3*Y x+t x)) (P : Finset V) :
    (∑ x, L x) + trial G (unionWeight Y L) t P ≤ peak (trial G (scaled Y) t) := by
  let B := closedNbhdSet G P
  let A := (univ \ B).filter (fun x => 0 < L x)
  have hd : Disjoint B A := disjoint_left.mpr fun _ h1 h2 =>
    (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
  have hd' : Disjoint P A := Disjoint.mono (fun _ h => self_covered h) (Subset.refl _) hd
  have hsub : B ∪ A ⊆ closedNbhdSet G (P ∪ A) := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact block_mono subset_union_left h
    · exact self_covered (mem_union_right _ h)
  have h1 := sum_le_sum_of_subset_of_nonneg (f := scaled Y) hsub
    (fun i _ _ => mul_nonneg (by norm_num) (hy i))
  rw [sum_union hd] at h1
  have h2 : (∑ x ∈ univ \ B, L x) ≤ ∑ x ∈ A, L x := by
    unfold A
    rw [sum_filter]
    apply sum_le_sum
    intro x _
    split <;> linarith
  have h3 : (∑ x ∈ A, L x) ≤ (∑ x ∈ A, scaled Y x) + ∑ x ∈ A, t x := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    exact (le_max_iff.mp (he i)).resolve_left (not_le.mpr (mem_filter.mp hi).2)
  have h4 := sum_sdiff (s₁ := B) (s₂ := univ) (subset_univ B) (f := L)
  apply le_trans _ (le_peak _ (P ∪ A))
  unfold trial
  rw [sum_union hd']
  have h5 : (∑ x ∈ closedNbhdSet G P, unionWeight Y L x) =
      (∑ x ∈ B, scaled Y x) - ∑ x ∈ B, L x := by
    simp only [unionWeight, scaled, sum_sub_distrib, B]
  rw [h5]
  linarith only [h1,h2,h3,h4]

theorem local_sampling_lower_bound [Nonempty V] {Y t L w : V → ℚ} {m : ℚ} {r s : Draw}
    (h0 : LocalData G Y L t (fun _ => 0) m r)
    (h1 : LocalData G Y (fun _ => 0) t (fun x => w x - L x) 0 s)
    (hl : ∀ x, 0 ≤ L x) (hw : ∀ x, L x ≤ w x)
    (he : ∀ x, L x ≤ max 0 (3*Y x+t x)) :
    (∑ x, L x) + gamma G *
      max (r.t * unweighted G) (ratio G w - (1-s.t)*unweighted G) ≤
      peak (trial G (scaled Y) t) := by
  let F := peak (trial G (scaled Y) t)
  let E := ∑ x, L x
  have hg := gamma_pos G
  have low (P : Finset V) := recover_weights (G := G) h0.loads he P
  have a0 : gamma G * (r.t * unweighted G) ≤ F-E := by
    have ha : r.t * peak (cost G) ≤ F-E := by
      obtain ⟨A,_,hA⟩ := exists_max_image (univ : Finset (Finset V)) (cost G) univ_nonempty
      obtain ⟨P,_,hP⟩ := sampling_target h0 (fun _ => le_rfl) A
      rw [sum_const_zero,add_zero] at hP
      have ht := mul_le_mul_of_nonneg_left
        (peak_le (f := cost G) (fun x => hA x (mem_univ _))) h0.valid.1
      exact ht.trans (hP.trans (le_sub_iff_add_le'.mpr (low P)))
    have hcost : weightedCost G (fun _ => 0) = cost G := by funext A; simp [weightedCost]
    unfold unweighted ratio
    rw [hcost,← mul_div_assoc, mul_div_cancel₀ _ hg.ne']
    exact ha
  have a1 : gamma G * (ratio G w - (1-s.t)*unweighted G) ≤ F-E := by
    have ha : peak (weightedCost G w) ≤ F-E+(1-s.t)*(unweighted G*gamma G) := by
      apply peak_le
      intro A
      obtain ⟨P,hP,hscore⟩ := sampling_target h1 (fun i => sub_nonneg.mpr (hw i)) A
      have hsub := block_mono (G := G) hP
      have hsum := sum_le_sum_of_subset_of_nonneg (f := L) hsub (fun x _ _ => hl x)
      have hcost := mul_le_mul_of_nonneg_left (cost_le G A) (sub_nonneg.mpr h1.valid.2.1)
      have heq : trial G (unionWeight Y (fun _ => 0)) t P =
          trial G (unionWeight Y L) t P + ∑ x ∈ closedNbhdSet G P, L x := by
        simp only [trial,unionWeight,sub_zero,sum_sub_distrib]
        ring
      rw [heq,sum_sub_distrib] at hscore
      unfold weightedCost
      change _ ≤ peak (trial G (scaled Y) t) - (∑ x, L x) + _
      linarith only [hscore,hsum,hcost,low P]
    rw [mul_sub,ratio,mul_div_cancel₀ _ hg.ne']
    linarith only [ha]
  rw [← le_sub_iff_add_le',mul_max_of_nonneg _ _ hg.le]
  exact max_le a0 a1

open Cert

theorem sampling_principle : SamplingPrinciple := by
  intro V W _ _ _ _ G H d r hd hu hr htest
  let Y := load H d
  let Q := adjacentLoad G H d
  let c := fun x => bonus (micro r.s) (micro r.a) (micro r.b) (micro r.z) (Y x) (Q x)
  let t := fun x => Y x - micro r.h + c x
  have he (x : V) : r.value (Y x) (Q x) = 3*Y x+t x+3*Q x := by
    change 4*Y x+3*Q x-micro r.h+c x = 3*Y x+(Y x-micro r.h+c x)+3*Q x
    ring
  have hex (x : V) : ∃ w, passes (r.first.draw r.t₀) (r.second.draw r.t₁)
      (micro r.z) (micro r.cap) (micro r.m) (Y x) (Q x) (r.value (Y x) (Q x)) w := by
    have hpos : 0 ≤ repeatLoad G H d x := repeat_nonneg _ _ _ _
    obtain ⟨h1,h2⟩ := local_bounds hd.covers x
    exact htest (load H d x) (adjacentLoad G H d x) (load_nonneg H d x)
      (adjacent_nonneg G H d x) (by linarith) (by linarith)
  choose w hw using hex
  let L := loss H d w
  have hc : Caps H d w (micro r.z) (micro r.cap) :=
    fun x => ⟨(hw x).1,(hw x).2.1,(hw x).2.2.1⟩
  have hl (x : V) : 0 ≤ L x := mul_nonneg (le_max_left _ _) (hc x).1
  have hlw (x : V) : L x ≤ w x := by
    have ht : max 0 (1-load H d x) ≤ 1 := max_le zero_le_one (by linarith [load_nonneg H d x])
    exact mul_le_of_le_one_left (hc x).1 ht
  have he' (x : V) : L x ≤ max 0 (3*Y x+t x) := by
    have h : L x ≤ max 0 (r.value (Y x) (Q x) - 3*Q x) := (hw x).2.2.2.2.1
    rwa [he,add_sub_cancel_right] at h
  have h0 : LocalData G Y L t (fun _ => 0) (micro r.m) (r.first.draw r.t₀) := by
    refine ⟨hr.first,hr.m,hr.m',load_nonneg H d,fun x => (hw x).2.2.2.1,?_⟩
    intro x
    rw [show neighbors G Y x = Q x from rfl,← he]
    exact (hw x).2.2.2.2.2.1
  have h1 : LocalData G Y (fun _ => 0) t (fun x => w x-L x) 0 (r.second.draw r.t₁) := by
    refine ⟨hr.second,le_rfl,by norm_num,load_nonneg H d,?_,?_⟩
    · exact fun x => mul_nonneg (step_bounds le_rfl _).1 (load_nonneg H d x)
    · intro x
      have hz : stepPrice 0 (Y x) = 0 := by simp [stepPrice]
      rw [show neighbors G Y x = Q x from rfl,← he,hz]
      exact (hw x).2.2.2.2.2.2
  have eq : DirectionScore G H d r = trial G (scaled Y) t := by
    funext P
    change score G H d c (micro r.h) P = _
    simp only [score,trial,scaled,t,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← mul_sum,Y,mass_load,size]
    ring
  refine ⟨w,hc,?_⟩
  have hret : Retention G r w =
      max ((r.first.draw r.t₀).t * unweighted G)
        (ratio G w - (1 - (r.second.draw r.t₁).t) * unweighted G) := by
    simp only [Retention, Sampler.draw]
  rw [eq,mul_add,refund,mul_div_cancel₀ _ (gamma_pos G).ne',hret]
  exact local_sampling_lower_bound (w := w) h0 h1 hl hlw he'

end

end Vizing73
