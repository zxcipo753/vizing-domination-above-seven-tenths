module

public import Vizing73.Edges

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Vizing73.Cert

variable {r : Direction} {c : Cell} {u v : ℚ}

theorem grid_values {m : ℤ} (hm : m % 5 = 0) :
    micro (3*m/5) = 3*micro m/5 ∧ micro (m/5) = micro m/5 := by
  have h1 : 5*((3*m/5 : ℤ) : ℚ) = 3*(m : ℚ) := by
    exact_mod_cast (show 5*(3*m/5) = 3*m by omega)
  have h2 : 5*((m/5 : ℤ) : ℚ) = (m : ℚ) := by
    exact_mod_cast (show 5*(m/5) = m by omega)
  unfold micro
  constructor <;> linarith

theorem grid_right {p : Point} (hm : r.m % 5 = 0) (hd : 0 < p.d) :
    micro (gridStep r.m p.x p.d) = stepPrice (micro r.m) p.X := by
  have hd' : (0 : ℚ) < p.d := by exact_mod_cast hd
  have he (x : ℤ) : S*p.x < x*p.d ↔ p.X < (x : ℚ)/1000000 := by
    rw [Point.X,div_lt_div_iff₀ hd' (by norm_num),mul_comm (p.x : ℚ)]
    unfold S
    norm_cast
  have h48 : S*p.x < 480000*p.d ↔ p.X < 48/100 := by rw [he]; norm_num
  have h56 : S*p.x < 565000*p.d ↔ p.X < 565/1000 := by rw [he]; norm_num
  have h63 : S*p.x < 630000*p.d ↔ p.X < 63/100 := by rw [he]; norm_num
  obtain ⟨h1,h2⟩ := grid_values hm
  unfold gridStep stepPrice
  simp only [h48,h56,h63]
  split_ifs <;> first | rfl | exact h1 | exact h2 | norm_num [micro]

theorem grid_left {p : Point} (hm : r.m % 5 = 0) (hn : 0 ≤ micro r.m)
    (hd : 0 < p.d) (hv : v < p.Y) :
    micro (gridLeft r.m p.y p.d) ≤ stepPrice (micro r.m) v := by
  have hd' : (0 : ℚ) < p.d := by exact_mod_cast hd
  have he (x : ℤ) : S*p.y ≤ x*p.d ↔ p.Y ≤ (x : ℚ)/1000000 := by
    rw [Point.Y,div_le_div_iff₀ hd' (by norm_num),mul_comm (p.y : ℚ)]
    unfold S
    norm_cast
  have h48 : S*p.y ≤ 480000*p.d ↔ p.Y ≤ 48/100 := by rw [he]; norm_num
  have h56 : S*p.y ≤ 565000*p.d ↔ p.Y ≤ 565/1000 := by rw [he]; norm_num
  have h63 : S*p.y ≤ 630000*p.d ↔ p.Y ≤ 63/100 := by rw [he]; norm_num
  obtain ⟨h1,h2⟩ := grid_values hm
  have h0 : micro 0 = 0 := by norm_num [micro]
  unfold gridLeft stepPrice
  simp only [h48,h56,h63]
  split_ifs <;> linarith

theorem checkCell_data (hc : checkCell r c = true) :
    checkPlane r c = true ∧ (∀ p ∈ c.poly, 0 < p.d) ∧
      ∀ p ∈ c.poly, gridStep r.m p.x p.d ≤ c.tax ∧ c.allowance ≤ gridLeft r.m p.y p.d := by
  simp only [checkCell,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_,hf⟩,_⟩,hb⟩,hv⟩,_⟩ := hc
  refine ⟨hf,fun p hp => (certified_point (verified_certified (hv p hp))).1,?_⟩
  intro p hp
  have he := hb p hp
  rw [checkBand,decide_eq_true_eq] at he
  exact ⟨he.1,he.2.1⟩

theorem price_bands (hc : checkCell r c = true) (hm : r.m % 5 = 0) (hn : 0 ≤ micro r.m)
    {e : Point × Point} (he : e ∈ cyclicPairs c.poly) (hu : straddles e u)
    (hv : v < (event e.1 e.2).height u) :
    stepPrice (micro r.m) u ≤ micro c.tax ∧ micro c.allowance ≤ stepPrice (micro r.m) v := by
  obtain ⟨_,hd,hb⟩ := checkCell_data hc
  obtain ⟨hp,hq⟩ := cyclic_mem he
  obtain ⟨t,ht,ht',_,h⟩ := on_segment (hd _ hp) (hd _ hq) hu
  have hx : ∃ p ∈ c.poly, p.X ≤ u := by
    rcases hu with hu | hu
    · exact ⟨_,hp,hu.1⟩
    · exact ⟨_,hq,hu.1⟩
  have hy : ∃ p ∈ c.poly, v < p.Y := by
    by_contra! hnot
    exact hv.not_ge (h.ge.trans ((mix_mono ht ht' (hnot _ hp) (hnot _ hq)).trans_eq (mix_self _ _)))
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  constructor
  · apply (step_decreases hn hx).trans
    rw [← grid_right hm (hd _ hp)]
    exact div_le_div_of_nonneg_right (cast_le (hb _ hp).1) (by norm_num)
  · apply le_trans _ (grid_left hm hn (hd _ hq) hy)
    exact div_le_div_of_nonneg_right (cast_le (hb _ hq).2) (by norm_num)

theorem choose_weight {L B F u z M V : ℚ}
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (hl : 0 ≤ L) (hb : 0 ≤ B)
    (h : (L = 0 ∧ B = 0) ∨ (1 ≤ u ∧ L = 0 ∧ B ≤ z ∧ B ≤ M*u) ∨
      (u ≤ 1 ∧ L ≤ F ∧ L ≤ V*u ∧ B ≤ z*u ∧ 0 ≤ L*u-B*(1-u) ∧ 0 ≤ M*u*u-B)) :
    ∃ w, 0 ≤ w ∧ w ≤ z ∧ w ≤ M*u ∧ max 0 (1-u)*w ≤ V*u ∧
      max 0 (1-u)*w ≤ max 0 F ∧ max 0 (1-u)*w ≤ L ∧ B ≤ w-max 0 (1-u)*w := by
  have h0 (he : B = 0) : 0 ≤ (0 : ℚ) ∧ 0 ≤ z ∧ 0 ≤ M*u ∧ max 0 (1-u)*0 ≤ V*u ∧
      max 0 (1-u)*0 ≤ max 0 F ∧ max 0 (1-u)*0 ≤ L ∧ B ≤ 0-max 0 (1-u)*0 := by
    simp only [mul_zero,sub_zero]
    exact ⟨le_rfl,hz,mul_nonneg hm hu,mul_nonneg hv hu,le_max_left _ _,hl,he.le⟩
  rcases h with ⟨_,h⟩ | ⟨h,_,hz',hm'⟩ | ⟨h,hf,hv',hz',hc,he⟩
  · exact ⟨0,h0 h⟩
  · refine ⟨B,hb,hz',hm',?_⟩
    rw [max_eq_left (by linarith : 1-u ≤ 0),zero_mul,sub_zero]
    exact ⟨mul_nonneg hv hu,le_max_left _ _,hl,le_rfl⟩
  rcases hu.eq_or_lt with hu | hu
  · exact ⟨0,h0 (by rw [← hu,mul_zero] at hz'; linarith)⟩
  have hl' : max 0 (1-u)*(B/u) ≤ L := by
    rw [max_eq_right (by linarith : 0 ≤ 1-u),← mul_div_assoc,div_le_iff₀ hu]
    linarith only [hc]
  refine ⟨B/u,div_nonneg hb hu.le,(div_le_iff₀ hu).mpr hz',
    (div_le_iff₀ hu).mpr (by linarith),hl'.trans hv',hl'.trans (hf.trans (le_max_right _ _)),hl',?_⟩
  rw [max_eq_right (by linarith : 0 ≤ 1-u)]
  field_simp
  linarith

theorem funded_passes (hr : Bounds r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hF : affine c.f u v ≤ r.value u v)
    (hA : stepPrice (micro r.m) u ≤ micro c.tax)
    (hV : micro c.allowance ≤ stepPrice (micro r.m) v) (h : Funded r c u v) :
    ∃ w, passes (r.first.draw r.t₀) (r.second.draw r.t₁) (micro r.z) (micro r.cap)
      (micro r.m) u v (r.value u v) w := by
  obtain ⟨L,B,⟨hl,hb,h0,h1,hm⟩,hq⟩ := h
  obtain ⟨w,hw,hz,hc,he,hg,hL,hB⟩ := choose_weight (F := r.value u v-3*v)
    hu hr.z hr.cap (step_bounds hr.m v).1 hl hb (by
      cases e : c.mode <;> simp only [e] at hm
      · exact .inl hm
      · exact .inr (.inr ⟨hm.1,hm.2.1.trans (by linarith),
          hm.2.2.1.trans (mul_le_mul_of_nonneg_right hV hu),hm.2.2.2,hq e⟩)
      · exact .inr (.inl hm))
  exact ⟨w,hw,hz,hc,he,hg,six_weaken hr.first hv hF hA hL le_rfl h0,
    six_weaken hr.second hv hF le_rfl le_rfl hB h1⟩

theorem interior_test (hc : checkLocal r = true) (q : Query r.s u v) :
    ∃ w, passes (r.first.draw r.t₀) (r.second.draw r.t₁) (micro r.z) (micro r.cap)
      (micro r.m) u v (r.value u v) w := by
  have hr := local_bounds_of_check hc
  simp only [checkLocal,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨⟨hparam,_⟩,hc⟩,⟨⟨⟨_,hbal⟩,_⟩,_⟩⟩ := hc
  have hm : r.m % 5 = 0 := by
    simp only [checkParams,Bool.and_eq_true,decide_eq_true_eq] at hparam
    exact hparam.1.1.2.2.2.2.2.2.2.2.1
  have hd := fun c h => (checkCell_data (hc c h)).2.1
  obtain ⟨c,hc',hw⟩ := cell_exists q _ hd hbal
  obtain ⟨⟨e,he,hu,hy⟩,⟨f,hf,hu',hz⟩⟩ := brackets _ _ c (hd _ hc') hw
  have hg := hc _ hc'
  obtain ⟨ha,hv⟩ := price_bands hg hm hr.m hf hu' hz
  exact funded_passes hr q.hu q.hv (plane_lower (checkCell_data hg).1 _ _) ha hv
    (vertical hy hz.le (on_crossing hg he hu) (on_crossing hg hf hu'))

end Vizing73.Cert
