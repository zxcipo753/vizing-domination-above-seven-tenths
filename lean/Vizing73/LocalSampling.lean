module

public import Vizing73.SamplingPlans

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {C : Finset V} {Y R t b : V → ℚ} {m : ℚ} {d : Draw}

def neighbors (G : SimpleGraph V) (Y : V → ℚ) (x : V) := ∑ z ∈ openNbhd G x, Y z
def scaled (Y : V → ℚ) (x : V) := 3 * Y x

def unionWeight (Y R : V → ℚ) (x : V) := 3*Y x-R x

structure LocalData (G : SimpleGraph V) (Y R t b : V → ℚ) (m : ℚ) (d : Draw) : Prop where
  valid : d.Valid m
  price : 0 ≤ m
  price' : m ≤ 1/2
  loads : ∀ x, 0 ≤ Y x
  bound : ∀ x, R x ≤ stepPrice m (neighbors G Y x)*Y x
  test : ∀ x, six d (Y x) (neighbors G Y x)
    (3*Y x+t x+3*neighbors G Y x) (stepPrice m (Y x)) (R x) (b x)

namespace LocalData

variable (h : LocalData G Y R t b m d)
include h

theorem w_bound (x : V) : (3-m)*Y x ≤ unionWeight Y R x := by
  have he := mul_le_mul_of_nonneg_right (step_bounds h.price (neighbors G Y x)).2 (h.loads x)
  unfold unionWeight
  linarith [h.bound x]

theorem w_nonneg (x : V) : 0 ≤ unionWeight Y R x :=
  (mul_nonneg (by linarith [h.price'] : 0 ≤ 3-m) (h.loads x)).trans (h.w_bound x)

theorem lone_share {x : V} (hx : Lone G C x) (p r : V → ℚ) (hr : 0 ≤ r x) :
    p x*(3*Y x+t x-R x) + r x*(3-stepPrice m (Y x))*neighbors G Y x + b x ≤
      share G C (unionWeight Y R) t b p r x := by
  have ho : outside G C x = openNbhd G x := by
    ext z
    rw [outside,mem_sdiff]
    exact and_iff_left_of_imp fun e hz => hx z hz (mem_openNbhd.mp e)
  have hw : (3-stepPrice m (Y x))*neighbors G Y x ≤
      ∑ z ∈ openNbhd G x, unionWeight Y R z := by
    rw [neighbors,mul_sum]
    apply sum_le_sum
    intro z hz
    have hx' : x ∈ openNbhd G z := mem_openNbhd.mpr (mem_openNbhd.mp hz).symm
    have hs : Y x ≤ neighbors G Y z :=
      single_le_sum (fun i _ => h.loads i) hx'
    have h1 := mul_le_mul_of_nonneg_right (step_decreases h.price hs) (h.loads z)
    unfold unionWeight
    linarith [h.bound z]
  rw [share,ite_eq_left hx,ho]
  change _ ≤ p x*(3*Y x-R x) + _ + _ + _
  linarith only [mul_le_mul_of_nonneg_left hw hr]

theorem exterior {x y : V} (hc : limited G 2 C) (hx : x ∈ C) (hy : y ∈ C)
    (e : G.Adj x y) :
    0 ≤ neighbors G Y x-Y y ∧
    (3-m)*(neighbors G Y x-Y y) ≤ ∑ z ∈ outside G C x, unionWeight Y R z := by
  have ho : outside G C x = (openNbhd G x).erase y := by
    ext z
    simp only [outside,mem_sdiff,mem_erase]
    exact ⟨fun h' => ⟨fun eq => h'.2 (eq.symm ▸ hy),h'.1⟩,
      fun h' => ⟨h'.2,fun hz => h'.1 (unique_neighbor hc hx hy e z hz (mem_openNbhd.mp h'.2))⟩⟩
  have hs : neighbors G Y x-Y y = ∑ z ∈ outside G C x, Y z := by
    rw [ho,sub_eq_iff_eq_add,neighbors,sum_erase_add _ _ (mem_openNbhd.mpr e)]
  rw [hs,mul_sum]
  exact ⟨sum_nonneg fun z _ => h.loads z,sum_le_sum fun z _ => h.w_bound z⟩

theorem edge_share {x y : V} (hc : limited G 2 C) (hx : x ∈ C) (hy : y ∈ C)
    (e : G.Adj x y) {p r : V → ℚ} {a B L : ℚ}
    (px : p x = 1/2) (py : p y = 1/2) (rx : r x = a) (ry : r y = a)
    (ha : 0 ≤ a) (hl : 3-2*a*(3-m) ≤ L)
    (ht : ∀ z, B ≤ 3*Y z+t z+3*neighbors G Y z-2*R z-L*(neighbors G Y z-Y z)+2*b z) :
    B ≤ share G C (unionWeight Y R) t b p r x + share G C (unionWeight Y R) t b p r y := by
  obtain ⟨h1,h2⟩ := h.exterior hc hx hy e
  obtain ⟨h3,h4⟩ := h.exterior hc hy hx e.symm
  have hn : ¬Lone G C x := fun h' => h' y hy e
  have hn' : ¬Lone G C y := fun h' => h' x hx e.symm
  rw [share,share,ite_eq_right hn,ite_eq_right hn',px,py,rx,ry]
  unfold unionWeight at *
  linarith only [ht x,ht y,mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_left h4 ha,mul_le_mul_of_nonneg_right hl (add_nonneg h1 h3)]

theorem triple_free (hc : limited G 2 C) (hC : C.card = 3)
    (hi : ∀ x ∈ C, Lone G C x) :
    ∃ P ⊆ C, 3*d.t ≤ trial G (unionWeight Y R) t P + ∑ x ∈ C, b x := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hC
  obtain ⟨a⟩ := independent_triple_plan G hxy hxz hyz d.k h.valid.2.2.1 h.valid.2.2.2.1
  obtain ⟨P,hP,hp⟩ := plan_selection a hc _ t b h.w_nonneg
  refine ⟨P,hP,le_trans ?_ hp⟩
  have hu (i : V) (hi' : i ∈ ({x,y,z} : Finset V)) :
      d.t ≤ share G {x,y,z} (unionWeight Y R) t b (fun _ => d.k/3) (fun _ => 1/2) i := by
    apply le_trans _ (h.lone_share (hi i hi') _ _ (by norm_num))
    linarith only [(h.test i).2.1]
  simpa only [sum_const,nsmul_eq_mul,hC,Nat.cast_ofNat] using
    sum_le_sum (s := {x,y,z}) hu

theorem triple_edge (hc : limited G 2 C) (hC : C.card = 3)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (e : G.Adj x y) :
    ∃ P ⊆ C, 3*d.t ≤ trial G (unionWeight Y R) t P + ∑ i ∈ C, b i := by
  have hs : ({x,y} : Finset V) ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have he : (C \ {x,y}).card = 1 := by rw [card_sdiff_of_subset hs,hC]; simp [e.ne]
  obtain ⟨z,hz⟩ := card_eq_one.mp he
  have hz' : z ∈ C \ {x,y} := by simp [hz]
  obtain ⟨hzc,hne⟩ := mem_sdiff.mp hz'
  simp only [mem_insert,mem_singleton,not_or] at hne
  have heq : C = {z,x,y} := by
    have ht := sdiff_union_of_subset hs
    rw [hz,singleton_union] at ht
    exact ht.symm
  subst C
  have hl : Lone G {z,x,y} z := by
    intro a ha ea
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ea.ne rfl
    · exact hne.2 (unique_neighbor hc hx hy e z hzc ea.symm)
    · exact hne.1 (unique_neighbor hc hy hx e.symm z hzc ea.symm)
  obtain ⟨_,_,_,_,hu,hu',_,_,hd,_⟩ := h.valid
  obtain ⟨a⟩ := mixed_plan e (Ne.symm hne.1) (Ne.symm hne.2) hl hu hu'
  let p := fun v => if v = z then (1 : ℚ) else 1/2
  let r := fun v => if v = z then 1-d.u/2 else d.u/2
  let f := share G {z,x,y} (unionWeight Y R) t b p r
  have h1 : d.bar ≤ f z := by
    apply le_trans _ (h.lone_share hl p r (by simp [r]; linarith))
    simp only [p,r,ite_eq_left rfl]
    linarith only [(h.test z).2.2.1]
  have h2 : 3*d.t-d.bar ≤ f x+f y := by
    apply h.edge_share hc hx hy e (a := d.u/2) (L := d.e)
      (ite_eq_right (Ne.symm hne.1)) (ite_eq_right (Ne.symm hne.2)) (ite_eq_right (Ne.symm hne.1)) (ite_eq_right (Ne.symm hne.2))
      (by linarith) (by linarith)
    exact fun v => (h.test v).2.2.2.1
  obtain ⟨P,hP,hp⟩ := plan_selection a hc _ t b h.w_nonneg
  refine ⟨P,hP,le_trans ?_ hp⟩
  change 3*d.t ≤ ∑ v ∈ ({z,x,y} : Finset V), f v
  rw [sum_insert (by simp [hne.1,hne.2]),sum_pair e.ne]
  linarith

theorem ordinary (hc : limited G 2 C) (h1 : C.card ≠ 1) (h3 : C.card ≠ 3) :
    ∃ P ⊆ C, d.t * componentValue C.card ≤ trial G (unionWeight Y R) t P + ∑ x ∈ C, b x := by
  obtain ⟨ht,_,_,_,_,_,hj,hj',_,_,hl,_⟩ := h.valid
  obtain ⟨a⟩ := large_plan hc hj hj'
  obtain ⟨P,hP,hp⟩ := plan_selection a hc _ t b h.w_nonneg
  refine ⟨P,hP,le_trans ?_ hp⟩
  have hv : 5*componentValue C.card ≤ 4*C.card := by unfold componentValue; omega
  have hv' : 5*(componentValue C.card : ℚ) ≤ 4*size C := by exact_mod_cast hv
  apply le_trans (b := size C * (4*d.t/5)) (by linarith [mul_le_mul_of_nonneg_left hv' ht])
  apply sum_blocks hc
  · intro x _ hx
    have hr : 0 ≤ largeR G C d.j x := by
      simp only [largeR,largeP,ite_eq_left hx]
      nlinarith
    apply le_trans _ (h.lone_share hx _ _ hr)
    simp only [largeR,largeP,ite_eq_left hx]
    linarith only [(h.test x).2.2.2.2.1]
  · intro x hx y hy e
    have hpx : largeP G C d.j x = 1/2 := ite_eq_right fun he => he _ hy e
    have hpy : largeP G C d.j y = 1/2 := ite_eq_right fun he => he _ hx e.symm
    apply h.edge_share hc hx hy e (a := 3/8) (L := d.l) hpx hpy
      (by norm_num [largeR,hpx]) (by norm_num [largeR,hpy]) (by norm_num) (by linarith)
    intro z
    linarith only [(h.test z).2.2.2.2.2]

theorem component (hc : limited G 2 C) :
    ∃ P ⊆ C, d.t * componentValue C.card ≤ trial G (unionWeight Y R) t P + ∑ x ∈ C, b x := by
  by_cases h1 : C.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    have hx : Lone G {x} x := by simp [Lone]
    obtain ⟨a⟩ := Plan.singleton (p := fun _ => 1) (r := fun _ => 1) G x
      zero_le_one le_rfl le_rfl
    obtain ⟨P,hP,hp⟩ := plan_selection a hc _ t b h.w_nonneg
    refine ⟨P,hP,le_trans ?_ hp⟩
    rw [sum_singleton,h1]
    norm_num [componentValue]
    apply le_trans _ (h.lone_share hx _ _ zero_le_one)
    linarith only [(h.test x).1]
  by_cases h3 : C.card = 3
  · rw [h3]
    have ht : d.t*(componentValue 3 : ℚ) = 3*d.t := by norm_num [componentValue]; ring
    rw [ht]
    by_cases hi : ∀ x ∈ C, Lone G C x
    · exact h.triple_free hc h3 hi
    unfold Lone at hi
    push Not at hi
    obtain ⟨x,hx,y,hy,e⟩ := hi
    exact h.triple_edge hc h3 hx hy e
  exact h.ordinary hc h1 h3

end LocalData
end

end Vizing73
