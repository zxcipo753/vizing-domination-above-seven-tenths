module

public import Vizing73.SamplingTest
public import Vizing73.CertReplay

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

open Cert

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}

def DirectionScore (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (r : Direction) (P : Finset V) :=
  score G H d (fun x => bonus (micro r.s) (micro r.a) (micro r.b) (micro r.z)
    (load H d x) (adjacentLoad G H d x)) (micro r.h) P

def Retention (G : SimpleGraph V) (r : Direction) (w : V → ℚ) : ℚ :=
  max (micro r.t₀ * unweighted G) (ratio G w - (1-micro r.t₁)*unweighted G)

def Achievable (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (r : Direction) : Prop :=
  ∃ w : V → ℚ, Caps H d w (micro r.z) (micro r.cap) ∧
    gamma G * (refund G H d w + Retention G r w) ≤ peak (DirectionScore G H d r)

def SamplingPrinciple : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop} {r : Direction},
    Board G H d → unweighted H ≤ 3-micro r.s → Bounds r → LocalTest r →
      Achievable G H d r

def PolygonPrinciple : Prop := ∀ r : Direction, checkLocal r = true → LocalTest r

theorem coupling_bound {e f B C d₁ d₂ x y : ℚ}
    (h1 : e+x ≤ C-2/25+f) (h2 : f+y ≤ B-2/25+e)
    (h3 : B-d₁ ≤ x) (h4 : C-d₂ ≤ y) : 16/100 ≤ d₁+d₂ := by
  linarith

def lossBound (l x : ℤ) (r t : Direction) := (deficit l x r t : ℚ) / 1000000000000

theorem retention_bound {l x : ℤ} {r : Direction} (t : Direction) (hr : Bounds r)
    (hlo : 2*micro l ≤ unweighted G) (hhi : unweighted G ≤ 2*micro x) (w : V → ℚ) :
    intercept G w (micro t.h) - lossBound l x r t ≤ Retention G r w := by
  have h0 : 0 ≤ micro r.t₀ := hr.first.1
  have h1 : micro r.t₁ ≤ 1 := hr.second.2.1
  have h2 : (3000000-(t.h : ℚ))*1000000-2*l*r.t₀ ≤ (deficit l x r t : ℚ) := by
    have h : (3000000-t.h)*1000000-2*l*r.t₀ ≤ deficit l x r t := le_max_left _ _
    exact_mod_cast h
  have h3 : 2*(x : ℚ)*(1000000-(r.t₁ : ℚ)) ≤ (deficit l x r t : ℚ) := by
    have h : 2*x*(1000000-r.t₁) ≤ deficit l x r t := le_max_right _ _
    exact_mod_cast h
  have h4 := mul_le_mul_of_nonneg_left hlo h0
  have h5 := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr h1)
  unfold intercept Retention lossBound
  rw [sub_le_iff_le_add]
  apply max_le
  · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    unfold micro at h5 ⊢
    linarith only [h3,h5]
  · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    unfold micro at h4 ⊢
    linarith only [h2,h4]

variable [Nonempty V] [Nonempty W]

theorem direction_upper (hd : Board G H d) {r : Direction} {x y : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ 750000)
    (hg : unweighted G ≤ 2*micro x) (hh : unweighted H ≤ 2*micro y)
    (hc : checkTransfer x y r = true) (hr : Bounds r)
    {w : W → ℚ} (hw : Caps G (Function.swap d) w (micro r.z) (micro r.cap)) :
    peak (DirectionScore G H d r) ≤
      gamma G * (intercept H w (micro r.h) - 2/25 + refund H G (Function.swap d) w) := by
  obtain ⟨he,tr⟩ := transfer_of_check hx hx' hc hr
  apply peak_le
  exact transferred_upper hd (by linarith) (by linarith) tr hw hr.z (by linarith [hr.z']) hr.cap

theorem direction_lower (low : SamplingPrinciple) (poly : PolygonPrinciple) (hd : Board G H d)
    {r : Direction} {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 750000)
    (hh : unweighted H ≤ 2*micro y) (hc : checkTransfer x y r = true)
    (hr : checkLocal r = true) : Achievable G H d r := by
  have he := (transfer_of_check hx hx' hc (local_bounds_of_check hr)).1
  exact low hd (by linarith) (local_bounds_of_check hr) (poly _ hr)

theorem exclude_box (low : SamplingPrinciple) (poly : PolygonPrinciple)
    (hd : Board G H d) {b : Box} {t : Test} (ht : leaf b t = true)
    (hb : Contains b (1000000*(unweighted G/2)) (1000000*(unweighted H/2))) : False := by
  obtain ⟨hl,hx,hj,hy⟩ := hb
  have gl : 2*micro b.l ≤ unweighted G := by unfold micro; linarith
  have gu : unweighted G ≤ 2*micro b.x := by unfold micro; linarith
  have hl' : 2*micro b.j ≤ unweighted H := by unfold micro; linarith
  have hu : unweighted H ≤ 2*micro b.y := by unfold micro; linarith
  rw [leaf,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hbl,hbx,hbx',hbj,hby,hby'⟩,ht⟩ := ht
  have hx0 : 0 ≤ b.x := by omega
  have hy0 : 0 ≤ b.y := by omega
  have hy1 : b.y ≤ 750000 := by omega
  cases t with
  | small =>
    unfold terminal at ht
    replace ht := of_decide_eq_true ht
    dsimp only [D] at ht
    have hq : 2*(b.y : ℚ) ≤ 79990 := by exact_mod_cast ht
    unfold micro at hu
    linarith [cost_floor hd]
  | direct r =>
    simp only [terminal,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hc,he,hz,hm,_,ht⟩,hr⟩ := ht
    have hR := local_bounds_of_check hr
    obtain ⟨w,hw,hlo⟩ := direction_lower low poly hd hx0 hbx' hu hc hr
    have hc0 : Caps G (Function.swap d) (fun _ => 0) (micro r.z) (micro r.cap) := by
      simp [Caps,hz,hm,micro]
    have hup := direction_upper hd hx0 hbx' gu hu hc hR hc0
    have h := le_of_mul_le_mul_left (hlo.trans hup) (gamma_pos G)
    have he' : intercept H (fun _ => 0) (micro r.h) = 2*micro b.y := by
      rw [intercept,he,(transfer_of_check hx0 hbx' hc hR).1]
      change max (unweighted H) _ = _
      rw [show 3-(3-2*micro b.y) = 2*micro b.y by ring,max_eq_right hu]
    have hw0 : w = fun _ => 0 := by
      funext x
      exact le_antisymm (by simpa [hz,micro] using (hw x).2.1) (hw x).1
    rw [hw0,he'] at h
    simp only [refund,loss,mul_zero,sum_const_zero,zero_div,zero_add,add_zero] at h
    unfold Retention at h
    have h1 : micro r.t₀ * unweighted G ≤ 2 * micro b.y - 2/25 :=
      (le_max_left _ _).trans h
    have h2 := mul_le_mul_of_nonneg_left gl (show 0 ≤ micro r.t₀ from hR.first.1)
    unfold D S at ht
    have h3 : (2*(b.y : ℚ)-79990)*1000000 < 2*(b.l : ℚ)*r.t₀ := by exact_mod_cast ht
    unfold micro at h1 h2
    linarith only [h1,h2,h3]
  | paired r t =>
    simp only [terminal,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hc,hc'⟩,hz,hm,hgap⟩,hr⟩,ht'⟩ := ht
    have hR := local_bounds_of_check hr
    have hT := local_bounds_of_check ht'
    obtain ⟨w,hw,hlo⟩ := direction_lower low poly hd hx0 hbx' hu hc hr
    obtain ⟨v,hv,hlo'⟩ := direction_lower low poly hd.swap hy0 hy1 gu hc' ht'
    have hv' : Caps G (Function.swap d) v (micro r.z) (micro r.cap) := by rwa [hz,hm]
    have hw' : Caps H d w (micro t.z) (micro t.cap) := by rwa [← hz,← hm]
    have hup := direction_upper hd hx0 hbx' gu hu hc hR hv'
    have hup' := direction_upper hd.swap hy0 hy1 hu gu hc' hT hw'
    have h1 := le_of_mul_le_mul_left (hlo.trans hup) (gamma_pos G)
    have h2 := le_of_mul_le_mul_left (hlo'.trans hup') (gamma_pos H)
    have h3 := coupling_bound h1 h2 (retention_bound t hR gl gu w)
      (retention_bound r hT hl' hu v)
    unfold S at hgap
    have h4 : 100*((deficit b.l b.x r t : ℚ) + deficit b.j b.y t r) <
        16*1000000*1000000 := by exact_mod_cast hgap
    unfold lossBound at h3
    linarith only [h3,h4]

theorem no_sparse_ordered (low : SamplingPrinciple) (poly : PolygonPrinciple)
    {U : Finset (V × W)} (h : Sparse G H U) (ho : unweighted H ≤ unweighted G) : False := by
  have hu := square_range h
  have hz : 0 ≤ unweighted H := ratio_nonneg H _
  obtain ⟨_,_,_,hb,ht⟩ := certificate_coverage_valid (unweighted G/2) (unweighted H/2)
    (by linarith) (by linarith) (by linarith)
  have hd : Board G H (fun g w => (g,w) ∈ U) :=
    ⟨board_of_dominating h.1,by rw [mass_of_finset]; exact h.2⟩
  exact exclude_box low poly hd ht hb

theorem domination_of_principles (low : SamplingPrinciple) (poly : PolygonPrinciple)
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (73 / 100 : ℚ) * domNum G * domNum H < domNum (cartesianProduct G H) := by
  by_contra! hc
  obtain ⟨U,hu,hU⟩ := exists_min_dominating (cartesianProduct G H)
  have h : Sparse G H U := ⟨hU,by unfold size; rw [hu]; exact hc⟩
  rcases le_total (unweighted H) (unweighted G) with ho | ho
  · exact no_sparse_ordered low poly h ho
  · exact no_sparse_ordered low poly h.swap ho

end

end Vizing73
