module

public import Vizing73.Slices

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Vizing73.Cert

def affine (f : Line) (x y : ℚ) : ℚ := micro f.a*x + micro f.b*y + micro f.c

theorem affine_at (f : Line) (p : Point) (hp : 0 < p.d) :
    affine f p.X p.Y = (f.eval p : ℚ)/(1000000*p.d) := by
  have hd : 0 < (p.d : ℚ) := by exact_mod_cast hp
  unfold affine micro Point.X Point.Y Line.eval
  push_cast
  field_simp

theorem affine_mix (f : Line) (t x y u v : ℚ) :
    affine f (mix t x u) (mix t y v) = mix t (affine f x y) (affine f u v) := by
  unfold affine mix
  ring

theorem plane_lower {r : Direction} {c : Cell} (hc : checkPlane r c = true) (u v : ℚ) :
    affine c.f u v ≤ r.value u v := by
  unfold checkPlane at hc
  replace hc := of_decide_eq_true hc
  dsimp only [T,S] at hc
  unfold Direction.value bonus affine
  rcases hc with ⟨ha,hb,hd⟩ | ⟨ha,hb,hd⟩ | ⟨ha,hb,hd⟩
  · apply le_trans _ (add_le_add_right (le_max_left _ _) _)
    rw [show c.f.a = 4000000-2*r.a by omega, show c.f.b = 3000000-r.a by omega,
      show c.f.c = 2*r.a-r.b-r.h by omega]
    unfold micro
    push_cast
    exact le_of_eq (by ring)
  · apply le_trans _ (add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) _)
    rw [show c.f.a = 4000000-r.z by omega,show c.f.b = 3000000-r.z by omega,
      show c.f.c = r.z-r.h by omega]
    unfold micro
    push_cast
    exact le_of_eq (by ring)
  · apply le_trans _ (add_le_add_right (le_trans (le_max_right _ _) (le_max_right _ _)) _)
    rw [show c.f.a = 4000000-3*r.z by omega,show c.f.b = 3000000-r.z by omega]
    have h : ((c.f.c : ℚ)+r.h)*1000000 ≤ (r.z : ℚ)*r.s := by exact_mod_cast hd
    unfold micro
    push_cast
    linarith only [h]

def unitScale : ℚ := 6000000000000000000
def amount (z : ℤ) (p : Point) : ℚ := z / (unitScale * p.d)

theorem cast_le {a b : ℤ} (h : a ≤ b) : (a : ℚ) ≤ b := by exact_mod_cast h

theorem expanded_sound {p : Point} {f : Line} {tax loss gain t : ℤ} {s : Sampler}
    (hp : 0 < p.d) (h : expanded p (f.eval p) tax loss gain t s = true) :
    six (s.draw t) p.X p.Y (affine f p.X p.Y) (micro tax)
      (amount loss p) (amount gain p) := by
  simp only [expanded,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  have hn : 0 < (p.d : ℚ) := by exact_mod_cast hp
  rw [affine_at _ _ hp]
  simp only [six,Sampler.draw,micro,amount,unitScale,Point.X,Point.Y]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hh := cast_le ha
    simp only [T,scale] at hh
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := cast_le hb
    simp only [T,S,scale] at hh
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := cast_le hc
    simp only [T,S,scale] at hh
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := cast_le hd
    simp only [scale] at hh
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := cast_le he
    simp only [T,S,scale] at hh
    push_cast at hh
    field_simp
    linarith only [hh]
  · have hh := cast_le hf
    simp only [scale] at hh
    push_cast at hh
    field_simp
    linarith only [hh]

theorem six_mix {s : Draw} {A t x y F L B x' y' F' L' B' : ℚ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (h : six s x y F A L B) (h' : six s x' y' F' A L' B') :
    six s (mix t x x') (mix t y y') (mix t F F') A (mix t L L') (mix t B B') := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨a',b',c',d',e',f'⟩ := h'
  have hw := sub_nonneg.mpr hu
  unfold six mix
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left a hw,mul_le_mul_of_nonneg_left a' ht]
  · linarith only [mul_le_mul_of_nonneg_left b hw,mul_le_mul_of_nonneg_left b' ht]
  · linarith only [mul_le_mul_of_nonneg_left c hw,mul_le_mul_of_nonneg_left c' ht]
  · linarith only [mul_le_mul_of_nonneg_left d hw,mul_le_mul_of_nonneg_left d' ht]
  · linarith only [mul_le_mul_of_nonneg_left e hw,mul_le_mul_of_nonneg_left e' ht]
  · linarith only [mul_le_mul_of_nonneg_left f hw,mul_le_mul_of_nonneg_left f' ht]

theorem six_weaken {s : Draw} {m u v F A L B F' A' L' B' : ℚ}
    (hs : s.Valid m) (hv : 0 ≤ v) (hF : F ≤ F') (hA : A' ≤ A) (hL : L' ≤ L) (hB : B ≤ B')
    (h : six s u v F A L B) : six s u v F' A' L' B' := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨_,_,hk,_,_,hu,hj,hj',_⟩ := hs
  have h1 := mul_le_mul_of_nonneg_right hA hv
  have h2 : 0 ≤ F'-L'-(F-L) := by linarith
  have h3 : 0 ≤ A*v-A'*v := sub_nonneg.mpr h1
  have h4 : 0 ≤ s.j-s.j^2/2 := by nlinarith
  unfold six
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith [mul_nonneg (by linarith : 0 ≤ s.k) h2]
  · linarith [mul_nonneg (sub_nonneg.mpr hu) h3]
  · linarith
  · linarith [mul_nonneg (by linarith : 0 ≤ s.j) h2,mul_nonneg h4 h3]
  · linarith

def LinearOK (r : Direction) (c : Cell) (u v L B : ℚ) : Prop :=
  0 ≤ L ∧ 0 ≤ B ∧
  six (r.first.draw r.t₀) u v (affine c.f u v) (micro c.tax) L 0 ∧
  six (r.second.draw r.t₁) u v (affine c.f u v) 0 0 B ∧
  match c.mode with
  | .zero => L = 0 ∧ B = 0
  | .high => 1 ≤ u ∧ L = 0 ∧ B ≤ micro r.z ∧ B ≤ micro r.cap*u
  | .active => u ≤ 1 ∧ L ≤ affine c.f u v-3*v ∧ L ≤ micro c.allowance*u ∧ B ≤ micro r.z*u

def QuadraticOK (r : Direction) (c : Cell) (u L B : ℚ) : Prop :=
  c.mode = .active → 0 ≤ L*u-B*(1-u) ∧ 0 ≤ micro r.cap*u*u-B

def Funded (r : Direction) (c : Cell) (u v : ℚ) :=
  ∃ L B, LinearOK r c u v L B ∧ QuadraticOK r c u L B

theorem linear_mix {r : Direction} {c : Cell} {t u v L B x y A D : ℚ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : LinearOK r c u v L B) (hq : LinearOK r c x y A D) :
    LinearOK r c (mix t u x) (mix t v y) (mix t L A) (mix t B D) := by
  obtain ⟨hl,hb,h0,h1,hp⟩ := hp
  obtain ⟨ha,hd,g0,g1,hq⟩ := hq
  have h0' := six_mix ht ht' h0 g0
  have h1' := six_mix ht ht' h1 g1
  rw [mix_self,← affine_mix] at h0' h1'
  refine ⟨mix_nonneg ht ht' hl ha,mix_nonneg ht ht' hb hd,h0',h1',?_⟩
  cases e : c.mode <;> simp only [e] at hp hq
  · obtain ⟨rfl,rfl⟩ := hp
    obtain ⟨rfl,rfl⟩ := hq
    exact ⟨mix_self _ _,mix_self _ _⟩
  · obtain ⟨a,b,d,f⟩ := hp
    obtain ⟨g,h,i,j⟩ := hq
    refine ⟨(mix_mono ht ht' a g).trans_eq (mix_self t 1),?_,?_,?_⟩
    · rw [affine_mix]
      have h' := mix_mono ht ht' b h
      unfold mix at h' ⊢
      linarith only [h']
    · have h' := mix_mono ht ht' d i
      unfold mix at h' ⊢
      linarith only [h']
    · have h' := mix_mono ht ht' f j
      unfold mix at h' ⊢
      linarith only [h']
  · obtain ⟨a,rfl,d,f⟩ := hp
    obtain ⟨g,rfl,i,j⟩ := hq
    refine ⟨(mix_self t 1).ge.trans (mix_mono ht ht' a g),mix_self _ _,
      (mix_mono ht ht' d i).trans_eq (mix_self _ _),?_⟩
    have h' := mix_mono ht ht' f j
    unfold mix at h' ⊢
    linarith only [h']

theorem vertical {r : Direction} {c : Cell} {u v y z : ℚ}
    (hy : y ≤ v) (hz : v ≤ z) (h1 : Funded r c u y) (h2 : Funded r c u z) : Funded r c u v := by
  obtain ⟨L,B,hl,hb⟩ := h1
  obtain ⟨A,D,ha,hd⟩ := h2
  obtain ⟨t,ht,ht',rfl⟩ := mix_between hy hz
  have h := linear_mix ht ht' hl ha
  rw [mix_self] at h
  refine ⟨_,_,h,?_⟩
  intro he
  obtain ⟨h1,h2⟩ := hb he
  obtain ⟨h3,h4⟩ := hd he
  have hc := mix_nonneg ht ht' h1 h3
  have hc' := mix_nonneg ht ht' h2 h4
  unfold mix at hc hc' ⊢
  constructor <;> linarith only [hc,hc']

end Vizing73.Cert
