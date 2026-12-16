module

public import Vizing73.PriceBands
public import Vizing73.Coupling

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Vizing73.Cert

theorem tail_six {s : Sampler} {t : ℤ} {m u v A F : ℚ}
    (ht : tailBounds s = true) (hs : (s.draw t).Valid m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (htail : 10 ≤ u ∨ 10 ≤ v)
    (hA : A ≤ 1/2) (hF : 33/10*u + 23/10*v - 3 ≤ F) :
    six (s.draw t) u v F A 0 0 := by
  rw [tailBounds,decide_eq_true_eq] at ht
  obtain ⟨hb,hb',he,he',hl,hl'⟩ := ht
  let a := s.draw t
  have hh : 10 ≤ u+v := by rcases htail with h | h <;> linarith
  have hb1 : -1 ≤ a.bar := by
    have h := cast_le hb
    norm_num at h
    change -1 ≤ micro s.bar
    unfold micro
    linarith
  have hb2 : a.bar ≤ 2 := by
    have h := cast_le hb'
    norm_num at h
    change micro s.bar ≤ 2
    unfold micro
    linarith
  have he0 : 0 ≤ a.e := div_nonneg (by exact_mod_cast he : (0 : ℚ) ≤ s.e) (by norm_num : (0 : ℚ) ≤ 1000000)
  have hl0 : 0 ≤ a.l := div_nonneg (by exact_mod_cast hl : (0 : ℚ) ≤ s.l) (by norm_num : (0 : ℚ) ≤ 1000000)
  have he1 : a.e ≤ 13/10 := by
    have h := cast_le he'
    norm_num at h
    change micro s.e ≤ 13/10
    unfold micro
    linarith
  have hl1 : a.l ≤ 13/10 := by
    have h := cast_le hl'
    norm_num at h
    change micro s.l ≤ 13/10
    unfold micro
    linarith
  change a.Valid m at hs
  obtain ⟨_,ht',hk,hk',_,hU,hj,hj',_⟩ := hs
  let I := (3-A)*v
  have hi : 5/2*v ≤ I := by
    unfold I
    linarith [mul_le_mul_of_nonneg_right hA hv]
  have hip : 0 ≤ I := by linarith
  have hbase : 5/2 ≤ F-3*v+I/2 := by linarith
  have htr : 3*a.t ≤ a.k*(F-3*v)+3/2*I := by
    have h0 : 0 ≤ F-3*v+(7/10*v+3) := by linarith
    have h2 := mul_le_mul_of_nonneg_right hk h0
    have h3 := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 7/10*v+3 by linarith)
    linarith
  have hj0 : 0 ≤ a.j := by linarith
  have hj1 : a.j/2 ≤ a.j-a.j^2/2 := by nlinarith
  change six a u v F A 0 0
  unfold six
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold I at *
    linarith
  · exact le_trans htr (by simp [I])
  · have h := mul_le_mul_of_nonneg_right hU hip
    unfold I at *
    linarith
  · linarith [mul_nonneg he0 hu,mul_le_mul_of_nonneg_right he1 hv]
  · have h := mul_le_mul_of_nonneg_right hj1 hip
    have h' := mul_le_mul_of_nonneg_left hbase hj0
    unfold I at *
    linarith
  · linarith [mul_nonneg hl0 hu,mul_le_mul_of_nonneg_right hl1 hv]

theorem all_loads (r : Direction) (hc : checkLocal r = true) : LocalTest r := by
  intro u v hu hv hsum hp
  by_cases h : u < 10 ∧ v < 10
  · exact interior_test hc ⟨hu,hv,h.1,h.2,hsum,hp⟩
  have ht : 10 ≤ u ∨ 10 ≤ v := by
    by_contra! hn
    exact h ⟨hn.1,hn.2⟩
  have hr := local_bounds_of_check hc
  simp only [checkLocal,Bool.and_eq_true] at hc
  have hF : 33/10*u+23/10*v-3 ≤ r.value u v := by
    unfold Direction.value bonus
    apply le_trans _ (add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) _)
    linarith only [hr.h,hr.z,mul_le_mul_of_nonneg_right hr.z' hu,
      mul_le_mul_of_nonneg_right hr.z' hv]
  refine ⟨0,le_rfl,hr.z,mul_nonneg hr.cap hu,?_,?_,?_,?_⟩
  · rw [mul_zero]
    exact mul_nonneg (step_bounds hr.m v).1 hu
  · rw [mul_zero]
    exact le_max_left _ _
  · rw [mul_zero]
    exact tail_six hc.2.1.2 hr.first hu hv ht ((step_bounds hr.m u).2.trans hr.m') hF
  · rw [mul_zero,sub_zero]
    exact tail_six hc.2.2 hr.second hu hv ht (by norm_num) hF

theorem polygon_principle : PolygonPrinciple := all_loads

end Vizing73.Cert
