module

public import Vizing73.Bootstrap
public import Vizing73.PolygonCert

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

-- Sampling constants are normalized once, independently of the chosen row.
structure Draw where
  t : ℚ
  k : ℚ
  u : ℚ
  j : ℚ
  bar : ℚ
  e : ℚ
  l : ℚ

def Draw.Valid (r : Draw) (m : ℚ) : Prop :=
  0 ≤ r.t ∧ r.t ≤ 1 ∧ 2 ≤ r.k ∧ r.k ≤ 3 ∧ 0 ≤ r.u ∧ r.u ≤ 1 ∧
  1/2 ≤ r.j ∧ r.j ≤ 1 ∧ 3-(3-m)*r.u ≤ r.e ∧ r.e ≤ 2 ∧
  (3+3*m)/4 ≤ r.l ∧ r.l ≤ 2

def stepPrice (m u : ℚ) : ℚ :=
  if u < 48/100 then m else if u < 565/1000 then 3*m/5 else if u < 63/100 then m/5 else 0

theorem step_bounds {m : ℚ} (hm : 0 ≤ m) (u : ℚ) : 0 ≤ stepPrice m u ∧ stepPrice m u ≤ m := by
  unfold stepPrice
  split_ifs <;> constructor <;> linarith

theorem step_decreases {m u v : ℚ} (hm : 0 ≤ m) (hu : u ≤ v) :
    stepPrice m v ≤ stepPrice m u := by
  unfold stepPrice
  split_ifs <;> linarith

def six (d : Draw) (u v F A R b : ℚ) : Prop :=
  let I := (3-A)*v
  2*d.t ≤ F-R-A*v+b ∧
  3*d.t ≤ d.k*(F-3*v-R)+3/2*I+3*b ∧
  d.bar ≤ F-R-A*v-d.u/2*I+b ∧
  3*d.t-d.bar ≤ F-2*R-d.e*(v-u)+2*b ∧
  4*d.t/5 ≤ d.j*(F-3*v-R)+(d.j-d.j^2/2)*I+b ∧
  8*d.t/5 ≤ F-2*R-d.l*(v-u)+2*b

def passes (d₀ d₁ : Draw) (z M m u v F w : ℚ) : Prop :=
  let L := max 0 (1-u) * w
  0 ≤ w ∧ w ≤ z ∧ w ≤ M*u ∧ L ≤ stepPrice m v*u ∧ L ≤ max 0 (F-3*v) ∧
    six d₀ u v F (stepPrice m u) L 0 ∧ six d₁ u v F 0 0 (w-L)

def micro (x : ℤ) : ℚ := (x : ℚ)/1000000

namespace Cert

def Sampler.draw (r : Sampler) (t : ℤ) : Draw :=
  ⟨micro t,micro r.k,micro r.u,micro r.j,micro r.bar,micro r.e,micro r.l⟩

def Direction.value (r : Direction) (u v : ℚ) :=
  4*u+3*v-micro r.h + bonus (micro r.s) (micro r.a) (micro r.b) (micro r.z) u v

def LocalTest (r : Direction) : Prop :=
  ∀ u v : ℚ, 0 ≤ u → 0 ≤ v → 1 ≤ u+v → micro r.s ≤ 3*u+v →
  ∃ w, passes (r.first.draw r.t₀) (r.second.draw r.t₁) (micro r.z) (micro r.cap)
    (micro r.m) u v (r.value u v) w

structure Bounds (r : Direction) : Prop where
  a : 1 ≤ micro r.a
  a' : micro r.a ≤ 2
  b : 0 ≤ micro r.b
  z : 0 ≤ micro r.z
  z' : micro r.z ≤ 7/10
  cap : 0 ≤ micro r.cap
  m : 0 ≤ micro r.m
  m' : micro r.m ≤ 1/2
  s : 3/2 ≤ micro r.s
  sh : micro r.s ≤ micro r.h
  h : micro r.h ≤ 3
  first : (r.first.draw r.t₀).Valid (micro r.m)
  second : (r.second.draw r.t₁).Valid 0

theorem sampler_bounds {r : Sampler} {m t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ S)
    (h : checkSampler r m = true) : (r.draw t).Valid (micro m) := by
  unfold checkSampler at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hk,hk',hu,hu',hj,hj',he,hl,hh⟩ := h
  obtain ⟨he',hl'⟩ := max_le_iff.mp hh
  simp only [Draw.Valid, Sampler.draw, micro]
  unfold S T at *
  have h1 : (0 : ℚ) ≤ t := by exact_mod_cast ht
  have h2 : (t : ℚ) ≤ 1000000 := by exact_mod_cast ht'
  have h3 : 2 * (1000000 : ℚ) ≤ r.k := by exact_mod_cast hk
  have h4 : (r.k : ℚ) ≤ 3000000 := by exact_mod_cast hk'
  have h5 : (0 : ℚ) ≤ r.u := by exact_mod_cast hu
  have h6 : (r.u : ℚ) ≤ 1000000 := by exact_mod_cast hu'
  have h7 : (1000000 : ℚ) ≤ 2*r.j := by exact_mod_cast hj
  have h8 : 2*(r.j : ℚ) ≤ 2*1000000 := by exact_mod_cast hj'
  have h9 : (3000000 : ℚ)*1000000-(3000000-(m : ℚ))*r.u ≤ r.e*1000000 := by exact_mod_cast he
  have h10 : (3000000 : ℚ)+3*m ≤ 4*r.l := by exact_mod_cast hl
  have h11 : (r.e : ℚ) ≤ 2*1000000 := by exact_mod_cast he'
  have h12 : (r.l : ℚ) ≤ 2*1000000 := by exact_mod_cast hl'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

theorem local_bounds_of_check {r : Direction} (h : checkLocal r = true) : Bounds r := by
  simp only [checkLocal,checkParams,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,ha',hb,hz,hz',hc,hm,hm',_,_,ht,ht',hu,hu',hs,hsh,hh⟩,hf⟩,hn⟩,_⟩,_⟩,_⟩ := h
  have h2 : (r.second.draw r.t₁).Valid 0 := by
    simpa [micro] using sampler_bounds hu hu' hn
  unfold S at ha ha'
  unfold T at hh
  have h1 : (1000000 : ℚ) ≤ r.a := by exact_mod_cast ha
  have h3 : (r.a : ℚ) ≤ 2*1000000 := by exact_mod_cast ha'
  have h4 : (0 : ℚ) ≤ r.b := by exact_mod_cast hb
  have h5 : (0 : ℚ) ≤ r.z := by exact_mod_cast hz
  have h6 : (r.z : ℚ) ≤ 700000 := by exact_mod_cast hz'
  have h7 : (0 : ℚ) ≤ r.cap := by exact_mod_cast hc
  have h8 : (0 : ℚ) ≤ r.m := by exact_mod_cast hm
  have h9 : (r.m : ℚ) ≤ 500000 := by exact_mod_cast hm'
  have h10 : (1500000 : ℚ) ≤ r.s := by exact_mod_cast hs
  have h11 : (r.s : ℚ) ≤ r.h := by exact_mod_cast hsh
  have h12 : (r.h : ℚ) ≤ 3000000 := by exact_mod_cast hh
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,sampler_bounds ht ht' hf,h2⟩
  all_goals
    unfold micro
    linarith only [h1,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

theorem transfer_of_check {x y : ℤ} {r : Direction}
    (hx : 0 ≤ x) (hx' : x ≤ 750000) (hc : checkTransfer x y r = true) (hr : Bounds r) :
    micro r.s = 3-2*micro y ∧
    Transfer (3-2*micro x) (micro r.s) (micro r.h) (micro r.a) (micro r.b) (micro r.cap) := by
  unfold checkTransfer at hc
  replace hc := of_decide_eq_true hc
  dsimp only [S,T,D] at hc
  obtain ⟨he,hb,hp,hc⟩ := hc
  have hx0 : (0 : ℚ) ≤ x := by exact_mod_cast hx
  have hx1 : (x : ℚ) ≤ 750000 := by exact_mod_cast hx'
  have hg : 3/2 ≤ 3-2*micro x := by unfold micro; linarith
  have hg' : 3-2*micro x ≤ 3 := by unfold micro; linarith
  have hq : micro r.s = 3-2*micro y := by unfold micro; rw [he]; push_cast; ring
  have ha := hr.a
  have hs := hr.s
  have hu : (0 : ℚ) < micro r.a := by linarith
  have hv : (0 : ℚ) < 2*micro r.s := by linarith
  have hw : (0 : ℚ) < 2*(3-2*micro x) := by linarith
  have hb' : (r.a : ℚ)*(2*(x : ℚ)-79990) ≤ (r.b : ℚ)*2*(3000000-2*(x : ℚ)) := by exact_mod_cast hb
  have hp' : (r.a : ℚ)*((3*(3000000-2*(x : ℚ))-4*1000000)*2*r.s+
      ((max 0 (2*y-79990) : ℤ) : ℚ)*1000000) ≤ 2*(3000000-2*(x : ℚ))*1000000*2*r.s := by
    exact_mod_cast hp
  have hc' : (r.a : ℚ)*365*1000000 ≤ 2*(3000000-2*(x : ℚ))*(100*(r.h : ℚ)-73*(r.cap : ℚ)) := by
    exact_mod_cast hc
  refine ⟨hq,⟨hg,hg',hs,hr.sh.trans hr.h,hr.sh,ha,?_,?_,?_⟩⟩
  · unfold initial
    rw [← mul_div_assoc,div_le_iff₀ hw]
    rcases max_choice (0 : ℚ) (3-(3-2*micro x)-slack) with he' | he'
    · rw [he',mul_zero]
      exact mul_nonneg hr.b hw.le
    · rw [he']
      unfold micro slack
      linarith only [hb']
  · unfold initial
    have he' : max 0 (3-micro r.s-slack) = micro (max 0 (2*y-79990)) := by
      rw [hq]
      unfold micro slack
      rcases max_choice (0 : ℤ) (2*y-79990) with h | h
      · have h' : (2*y-79990 : ℤ) ≤ 0 := by omega
        have hy : 2*(y : ℚ)-79990 ≤ 0 := by exact_mod_cast h'
        rw [h,max_eq_left (by linarith)]
        norm_num
      · have h' : 0 ≤ (2*y-79990 : ℤ) := by omega
        have hy : 0 ≤ 2*(y : ℚ)-79990 := by exact_mod_cast h'
        rw [h,max_eq_right (by linarith)]
        push_cast
        ring
    rw [he', le_div_iff₀ hu,add_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',
      div_le_iff₀ hv]
    unfold micro
    linarith only [hp']
  · rw [div_mul_eq_mul_div,le_div_iff₀ hu]
    unfold micro
    linarith only [hc']

end Cert

end Vizing73
