module

public import Vizing73.Interpolation

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Vizing73.Cert

variable {r : Direction} {c : Cell} {a b : Sample}

theorem certified_point (h : certified r c a = true) :
    0 < a.p.d ∧ LinearOK r c a.p.X a.p.Y (amount a.loss a.p) (amount a.gain a.p) ∧
      (c.mode = .active → 0 ≤ a.C ∧ 0 ≤ a.E (r.cap*scale)) := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hl,hb⟩,h0⟩,h1⟩,haux⟩ := h
  have hd : 0 < (a.p.d : ℚ) := by exact_mod_cast hp
  have he0 := expanded_sound (f := c.f) hp h0
  have he1 := expanded_sound (f := c.f) hp h1
  have ha : amount 0 a.p = 0 := by simp [amount]
  rw [ha] at he0 he1
  rw [show micro 0 = 0 by norm_num [micro]] at he1
  have hscale : 0 < unitScale := by norm_num [unitScale]
  refine ⟨hp,⟨div_nonneg (cast_le hl) (mul_pos hscale hd).le,
    div_nonneg (cast_le hb) (mul_pos hscale hd).le,he0,he1,?_⟩,?_⟩
  · cases e : c.mode <;> simp only [e,decide_eq_true_eq] at haux
    · simp [haux.1,haux.2,ha]
    · obtain ⟨hu,hv,hw,hz,_⟩ := haux
      have h2 := cast_le hv
      have h3 := cast_le hw
      have h4 := cast_le hz
      simp only [T,scale] at h2 h3 h4
      push_cast at h2 h3 h4
      rw [affine_at _ _ hp]
      refine ⟨(div_le_iff₀ hd).mpr (by rw [one_mul]; exact cast_le hu),?_,?_,?_⟩
      all_goals
        simp only [amount,unitScale,micro,Point.X,Point.Y]
        field_simp
        linarith only [h2,h3,h4]
    · obtain ⟨hu,hv,hw,hz⟩ := haux
      have h3 := cast_le hw
      have h4 := cast_le hz
      simp only [scale] at h3 h4
      push_cast at h3 h4
      refine ⟨(le_div_iff₀ hd).mpr (by rw [one_mul]; exact cast_le hu),hv.symm ▸ ha,?_,?_⟩
      all_goals
        simp only [amount,unitScale,micro,Point.X]
        field_simp
        linarith only [h3,h4]
  · intro e
    simp only [e,decide_eq_true_eq] at haux
    exact haux.2.2.2.2

theorem edge_forms (ha : certified r c a = true) (hb : certified r c b = true)
    (e : c.mode = .active) (he : edgeOK (r.cap*scale) a b = true)
    {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : a.p.d*x+b.p.d*y = 1) :
    let U := a.p.x*x+b.p.x*y
    let A := a.loss*x+b.loss*y
    let B := a.gain*x+b.gain*y
    0 ≤ A/unitScale*U-B/unitScale*(1-U) ∧ 0 ≤ micro r.cap*U*U-B/unitScale := by
  obtain ⟨ha1,ha2⟩ := (certified_point ha).2.2 e
  obtain ⟨hb1,hb2⟩ := (certified_point hb).2.2 e
  rw [edgeOK,Bool.and_eq_true] at he
  have h1 := quadOK_sound _ _ _ ha1 hb1 he.1 x y hx hy
  have h2 := quadOK_sound _ _ _ ha2 hb2 he.2 x y hx hy
  simp only [Sample.C,Sample.E,scale] at h1 h2
  push_cast at h1 h2
  have h3 := congrArg (fun d : ℚ => (a.gain*x+b.gain*y)*d) hn
  dsimp only [micro,unitScale] at h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

theorem edge_direct (ha : certified r c a = true) (hb : certified r c b = true)
    (he : c.mode = .active → edgeOK (r.cap*scale) a b = true)
    {u v : ℚ} (hu : Along a.p b.p u v) : Funded r c u v := by
  obtain ⟨t,ht,ht',rfl,rfl⟩ := hu
  obtain ⟨h1,hA,_⟩ := certified_point ha
  obtain ⟨h2,hB,_⟩ := certified_point hb
  refine ⟨_,_,linear_mix ht ht' hA hB,?_⟩
  intro e
  have hd : 0 < (a.p.d : ℚ) := by exact_mod_cast h1
  have hk : 0 < (b.p.d : ℚ) := by exact_mod_cast h2
  let x := (1-t)/(a.p.d : ℚ)
  let y := t/(b.p.d : ℚ)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht') hd.le
  have hy : 0 ≤ y := div_nonneg ht hk.le
  have hn : a.p.d*x+b.p.d*y = 1 := by
    unfold x y
    rw [mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hk.ne',sub_add_cancel]
  have hu : mix t a.p.X b.p.X = a.p.x*x+b.p.x*y := by
    unfold Point.X mix x y
    ring
  have hm (A B : ℤ) : mix t (amount A a.p) (amount B b.p) =
      (A*x+B*y)/unitScale := by
    unfold amount mix x y
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hu,hm,hm]
  exact edge_forms ha hb e (he e) hx hy hn

theorem midpoint_eq {p q : Point} (hp : 0 < p.d) (hq : 0 < q.d) :
    (midpoint p q).X = (p.X+q.X)/2 ∧ (midpoint p q).Y = (p.Y+q.Y)/2 := by
  let d : Point := ⟨p.x*q.d+q.x*p.d,p.y*q.d+q.y*p.d,2*p.d*q.d⟩
  have ex := reducePoint_exact d
  obtain ⟨hg,hx,hy,hd⟩ := ex
  have h (i j z : ℤ) (hz : signedDivisor d * z = i*q.d+j*p.d) :
      (z : ℚ)/((reducePoint d).d : ℚ) = ((i : ℚ)/p.d+(j : ℚ)/q.d)/2 := by
    have h1 : (p.d : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have h2 : (q.d : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have h3 : (signedDivisor d : ℚ) ≠ 0 := by exact_mod_cast hg
    have he1 : (signedDivisor d : ℚ)*z = (i : ℚ)*q.d+j*p.d := by exact_mod_cast hz
    have he2 : (signedDivisor d : ℚ)*(reducePoint d).d = 2*(p.d : ℚ)*q.d := by
      change signedDivisor d * (reducePoint d).d = 2*p.d*q.d at hd
      exact_mod_cast hd
    rw [← mul_div_mul_left _ _ h3,he1,he2]
    field_simp
  exact ⟨h p.x q.x _ hx,h p.y q.y _ hy⟩

theorem halves {p q m : Point} (hm : m.X = (p.X+q.X)/2 ∧ m.Y = (p.Y+q.Y)/2)
    {u v : ℚ} (h : Along p q u v) : Along p m u v ∨ Along m q u v := by
  obtain ⟨t,ht,ht',rfl,rfl⟩ := h
  rcases le_total t (1/2) with he | he
  · left
    refine ⟨2*t,by linarith,by linarith,?_,?_⟩ <;> simp only [mix,hm.1,hm.2] <;> ring
  · right
    refine ⟨2*t-1,by linarith,by linarith,?_,?_⟩ <;> simp only [mix,hm.1,hm.2] <;> ring

theorem edge_sound (n : ℕ) (ha : certified r c a = true) (hb : certified r c b = true)
    (he : c.mode = .active → checkEdge r c n a b = true)
    {u v : ℚ} (hu : Along a.p b.p u v) : Funded r c u v := by
  induction n generalizing a b with
  | zero => exact edge_direct ha hb (fun e => by simpa only [checkEdge] using he e) hu
  | succ n ih =>
    by_cases hc : c.mode = .active
    · have h := he hc
      rw [checkEdge,Bool.or_eq_true] at h
      rcases h with h | h
      · exact edge_direct ha hb (fun _ => h) hu
      simp only [Bool.and_eq_true,verified] at h
      obtain ⟨⟨⟨_,hm⟩,hl⟩,hr⟩ := h
      have he' := midpoint_eq (certified_point ha).1 (certified_point hb).1
      rcases halves he' hu with hleft | hright
      · exact ih ha hm (fun _ => hl) hleft
      · exact ih hm hb (fun _ => hr) hright
    · exact edge_direct ha hb (fun h => (hc h).elim) hu

theorem verified_certified {p : Point} (h : verified r c p = true) :
    certified r c (statsAt r c p) = true := by
  simp only [verified,Bool.and_eq_true] at h
  exact h.2

theorem on_crossing {u : ℚ} {e : Point × Point} (hc : checkCell r c = true)
    (he : e ∈ cyclicPairs c.poly) (hu : straddles e u) :
    Funded r c u ((event e.1 e.2).height u) := by
  simp only [checkCell,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨_,hv⟩,hs⟩ := hc
  have h1 := verified_certified (hv _ (cyclic_mem he).1)
  have h2 := verified_certified (hv _ (cyclic_mem he).2)
  apply edge_sound 16 h1 h2
  · intro h
    simp only [checkSides,h,ite_true,List.all_eq_true] at hs
    exact hs _ he
  · exact on_segment (certified_point h1).1 (certified_point h2).1 hu

end Vizing73.Cert
