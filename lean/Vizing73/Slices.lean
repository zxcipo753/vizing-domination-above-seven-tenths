module

public import Vizing73.RayBalance

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Vizing73.Cert

def mix (t a b : ℚ) := (1-t)*a+t*b

theorem mix_between {a b x : ℚ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ mix t a b = x := by
  rcases (ha.trans hb).eq_or_lt with h | h
  · exact ⟨0,le_rfl,zero_le_one,by unfold mix; linarith⟩
  have h' : 0 < b-a := by linarith
  refine ⟨(x-a)/(b-a),div_nonneg (by linarith) h'.le,(div_le_iff₀ h').mpr (by linarith),?_⟩
  unfold mix
  field_simp
  ring

theorem mix_mono {t a b x y : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : a ≤ x) (hy : b ≤ y) :
    mix t a b ≤ mix t x y :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hy ht)

theorem mix_self (t x : ℚ) : mix t x x = x := by unfold mix; ring

theorem mix_nonneg {t a b : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix t a b := (mix_self t 0).ge.trans (mix_mono ht ht' ha hb)

def Along (p q : Point) (u v : ℚ) :=
  ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ mix t p.X q.X = u ∧ mix t p.Y q.Y = v

theorem event_slope (p q : Point) (hp : 0 < p.d) (hq : 0 < q.d) (hne : p.X ≠ q.X) :
    (event p q).dx ≠ 0 ∧ (event p q).slope * (q.X-p.X) = q.Y-p.Y := by
  have hd : (p.d : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd' : (q.d : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdx : (q.x : ℚ)*p.d-p.x*q.d ≠ 0 := by
    intro h
    exact hne ((div_eq_div_iff hd hd').mpr (sub_eq_zero.mp h).symm)
  refine ⟨by change q.x*p.d-p.x*q.d ≠ 0; exact_mod_cast hdx,?_⟩
  simp only [Event.slope,event,Point.X,Point.Y, Int.cast_sub,Int.cast_mul]
  have hdx' : (p.d : ℚ)*q.x-q.d*p.x ≠ 0 := by intro h; exact hdx (by linarith)
  field_simp

theorem on_segment {p q : Point} {u : ℚ} (hp : 0 < p.d) (hq : 0 < q.d)
    (hu : p.X ≤ u ∧ u < q.X ∨ q.X ≤ u ∧ u < p.X) :
    Along p q u ((event p q).height u) := by
  have hne : p.X ≠ q.X := by rcases hu with h | h <;> linarith
  have hex : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ mix t p.X q.X = u := by
    rcases hu with ⟨h,k⟩ | ⟨h,k⟩
    · exact mix_between h k.le
    · obtain ⟨t,ht,ht',he⟩ := mix_between h k.le
      refine ⟨1-t,by linarith,by linarith,?_⟩
      unfold mix at he ⊢
      linarith
  obtain ⟨t,ht,ht',rfl⟩ := hex
  refine ⟨t,ht,ht',rfl,?_⟩
  change mix t p.Y q.Y = p.Y + (event p q).slope * (mix t p.X q.X-p.X)
  unfold mix
  linarith only [congrArg (t * ·) (event_slope p q hp hq hne).2]

theorem height_swap {p q : Point} (hp : 0 < p.d) (hq : 0 < q.d) (hne : p.X ≠ q.X)
    (u : ℚ) : (event p q).height u = (event q p).height u := by
  have h1 := (event_slope p q hp hq hne).2
  have h2 := (event_slope q p hq hp hne.symm).2
  have hs : (event p q).slope = (event q p).slope :=
    mul_right_cancel₀ (sub_ne_zero.mpr hne) (by linarith only [h1,h2])
  change p.Y + (event p q).slope * (u-p.X) = q.Y + (event q p).slope * (u-q.X)
  rw [← hs]
  linarith only [h1]

theorem cyclic_cancel (f : Point → ℚ) (ps : Polygon) :
    total (fun e : Point × Point => f e.2 - f e.1) (cyclicPairs ps) = 0 := by
  have h (xs : Polygon) (x : Point) :
      total (fun e : Point × Point => f e.2 - f e.1) ((x :: xs).zip xs) =
        f (xs.getLast?.getD x) - f x := by
    induction xs generalizing x with
    | nil => simp [total]
    | cons y ys ih =>
      rw [List.zip_cons_cons,total_cons,ih,List.getLast?_cons]
      simp only [Option.getD_some]
      ring
  unfold cyclicPairs
  split
  · simp [total]
  next x he => rw [h,he]; simp

def straddles (e : Point × Point) (u : ℚ) :=
  e.1.X ≤ u ∧ u < e.2.X ∨ e.2.X ≤ u ∧ u < e.1.X

def rayDelta (u v : ℚ) (e : Point × Point) :=
  weight u v (event e.2 e.1) - weight u v (event e.1 e.2)

theorem winding_eq (u v : ℚ) (c : Cell) :
    winding u v c = total (rayDelta u v) (cyclicPairs c.poly) := by
  unfold winding starts ends
  generalize cyclicPairs c.poly = xs
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,total_cons,total_cons,total_cons,← ih]
    unfold rayDelta
    ring

theorem constant_crossing (u v a : ℚ) (c : Cell) (hd : ∀ p ∈ c.poly, 0 < p.d)
    (h : ∀ e ∈ cyclicPairs c.poly, straddles e u →
      (if v < (event e.1 e.2).height u then (1 : ℚ) else 0) = a) : winding u v c = 0 := by
  let f := fun p : Point => if p.X ≤ u then a else 0
  rw [winding_eq,← cyclic_cancel f c.poly]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨p,q⟩ he
  have hp : 0 < p.d := hd _ (cyclic_mem he).1
  have hq : 0 < q.d := hd _ (cyclic_mem he).2
  change weight u v (event q p) - weight u v (event p q) = f q - f p
  by_cases hne : p.X = q.X
  · have hdx (x y : Point) (h1 : 0 < x.d) (h2 : 0 < y.d) (e : x.X = y.X) :
        (event x y).dx = 0 := by
      have ht := (div_eq_div_iff (by exact_mod_cast h1.ne' : (x.d : ℚ) ≠ 0)
        (by exact_mod_cast h2.ne' : (y.d : ℚ) ≠ 0)).mp e
      change y.x*x.d-x.x*y.d = 0
      exact sub_eq_zero.mpr (by exact_mod_cast ht.symm)
    simp [weight,hdx p q hp hq hne,hdx q p hq hp hne.symm,f,hne]
  have e1 := (event_slope p q hp hq hne).1
  have e2 := (event_slope q p hq hp (Ne.symm hne)).1
  change (if (event q p).dx ≠ 0 ∧ q.X ≤ u ∧ v < (event q p).height u then (1 : ℚ) else 0) -
    (if (event p q).dx ≠ 0 ∧ p.X ≤ u ∧ v < (event p q).height u then 1 else 0) = _
  rw [← height_swap hp hq hne]
  by_cases hu : p.X ≤ u <;> by_cases hv : q.X ≤ u
  · simp [hu,hv,e1,e2,f]
  · have ht := h (p,q) he (Or.inl ⟨hu,lt_of_not_ge hv⟩)
    change (if v < (event p q).height u then (1 : ℚ) else 0) = a at ht
    simp [hu,hv,e1,e2,f,ht]
  · have ht := h (p,q) he (Or.inr ⟨hv,lt_of_not_ge hu⟩)
    change (if v < (event p q).height u then (1 : ℚ) else 0) = a at ht
    simp [hu,hv,e1,e2,f,ht]
  · simp [hu,hv,f]

theorem brackets (u v : ℚ) (c : Cell) (hd : ∀ p ∈ c.poly, 0 < p.d)
    (h : winding u v c ≠ 0) :
    (∃ e ∈ cyclicPairs c.poly, straddles e u ∧ (event e.1 e.2).height u ≤ v) ∧
    (∃ e ∈ cyclicPairs c.poly, straddles e u ∧ v < (event e.1 e.2).height u) := by
  constructor
  · by_contra! hn
    exact h (constant_crossing u v 1 c hd fun e he hu => ite_eq_left (hn _ he hu))
  · by_contra! hn
    exact h (constant_crossing u v 0 c hd fun e he hu => ite_eq_right (hn _ he hu).not_gt)

end Vizing73.Cert
