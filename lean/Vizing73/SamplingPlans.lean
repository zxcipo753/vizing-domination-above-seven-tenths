module

public import Vizing73.Allocation

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset V}

def largeP (G : SimpleGraph V) (C : Finset V) (j : ℚ) (x : V) :=
  if Lone G C x then j else (1/2 : ℚ)

def largeR (G : SimpleGraph V) (C : Finset V) (j : ℚ) (x : V) :=
  largeP G C j x - (largeP G C j x)^2/2

theorem large_plan (hc : limited G 2 C) {j : ℚ} (hj : 1/2 ≤ j) (hj' : j ≤ 1) :
    Nonempty (Plan G (largeP G C j) (largeR G C j) C) := by
  let p := largeP G C j
  let r := largeR G C j
  have hass (x y : V) : r x+r y ≤ p x+(1-p x)*p y := by
    change p x - (p x)^2/2 + (p y-(p y)^2/2) ≤ _
    nlinarith [sq_nonneg (p x-p y)]
  have he (x : V) : r x ≤ p x := sub_le_self _ (by positivity)
  have hmake (A : Finset V) (ha : A ⊆ C) (hcl : ∀ x ∈ A, ∀ y ∈ C, G.Adj x y → y ∈ A) :
      Nonempty (Plan G p r A) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · exact ⟨⟨Law.point ∅ Subset.rfl,by simp,by simp,by simp,by simp⟩⟩
      have hblock : ∃ B ⊆ A, x ∈ B ∧ (∀ y ∈ B, ∀ z ∈ C, G.Adj y z → z ∈ B) ∧
          Nonempty (Plan G p r B) := by
        by_cases h : Lone G C x
        · refine ⟨{x},singleton_subset_iff.mpr hx,mem_singleton_self _,?_,?_⟩
          · intro y hy z hz e
            obtain rfl := mem_singleton.mp hy
            exact (h z hz e).elim
          · have hp : p x = j := ite_eq_left h
            exact Plan.singleton G x (by linarith) (by linarith) (he _)
        unfold Lone at h
        push Not at h
        obtain ⟨y,hy,hxy⟩ := h
        have hp : p x = 1/2 := ite_eq_right (fun e => e y hy hxy)
        have hq : p y = 1/2 := ite_eq_right (fun e => e x (ha hx) hxy.symm)
        have hyA := hcl x hx y hy hxy
        refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hyA),by simp,?_,
          Plan.pair G x y hxy.ne hp hq ((he x).trans hp.le) ((he y).trans hq.le)⟩
        intro u hu v hv e
        simp only [mem_insert,mem_singleton] at hu ⊢
        rcases hu with rfl | rfl
        · exact .inr (unique_neighbor hc (ha hx) hy hxy v hv e)
        · exact .inl (unique_neighbor hc hy (ha hx) hxy.symm v hv e)
      obtain ⟨B,hb,hxb,hs,⟨b⟩⟩ := hblock
      have hlt : A \ B ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hxb⟩
      have hd : Disjoint B (A \ B) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
      have hcr : ∀ u ∈ B, ∀ v ∈ A \ B, ¬G.Adj u v := by
        intro u hu v hv e
        obtain ⟨hva,hvb⟩ := mem_sdiff.mp hv
        exact hvb (hs _ hu _ (ha hva) e)
      have hrest : ∀ u ∈ A \ B, ∀ v ∈ C, G.Adj u v → v ∈ A \ B := by
        intro u hu v hv e
        exact mem_sdiff.mpr ⟨hcl _ (mem_sdiff.mp hu).1 _ hv e,
          fun hv' => hcr v hv' u hu e.symm⟩
      obtain ⟨a⟩ := ih _ hlt (sdiff_subset.trans ha) hrest
      have htotal := Plan.combine b a hd hcr (fun u _ v _ => hass u v)
      rw [union_sdiff_of_subset hb] at htotal
      exact ⟨htotal⟩
  exact hmake C Subset.rfl fun _ _ _ hy _ => hy

omit [Fintype V] in
theorem independent_triple_plan (G : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (k : ℚ) (hk : 2 ≤ k) (hk' : k ≤ 3) :
    Nonempty (Plan G (fun _ => k/3) (fun _ => 1/2) {x,y,z}) := by
  let a : Law {x,y,z} := Law.point {x,y} (by simp)
  let b : Law {x,y,z} := Law.point {x,z} (by simp)
  let c : Law {x,y,z} := Law.point {y,z} (by simp)
  let pairs := Law.mix (1/3) (by norm_num) (by norm_num) a
    (Law.mix (1/2) (by norm_num) (by norm_num) b c)
  let m := Law.mix (3-k) (by linarith) (by linarith) pairs
    (Law.point {x,y,z} Subset.rfl)
  have hm : ∀ u ∈ ({x,y,z} : Finset V), ∀ v ∈ ({x,y,z} : Finset V), u ≠ v →
      m.avg (hit u v) = 1 := by
    intro u hu v hv h
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (h rfl).elim | simp [m,pairs,a,b,c,Law.mix,Law.point,hit]
  refine ⟨⟨m,?_,fun _ _ => by linarith,?_,fun u hu v hv e => (hm u hu v hv e.ne).ge⟩⟩
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;>
      simp [m,pairs,a,b,c,Law.mix,Law.point,mark,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm] <;> ring
  · intro u hu v hv h
    rw [hm u hu v hv h]
    norm_num

omit [Fintype V] in
theorem mixed_plan {x y z : V} (hxy : G.Adj x y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : Lone G {z,x,y} z) {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Nonempty (Plan G (fun v => if v = z then 1 else 1/2)
      (fun v => if v = z then 1-u/2 else u/2) {z,x,y}) := by
  let p := fun v => if v = z then (1 : ℚ) else 1/2
  let r := fun v => if v = z then 1-u/2 else u/2
  have hp : p z = 1 := ite_eq_left rfl
  have hr : r z = 1-u/2 := ite_eq_left rfl
  obtain ⟨a⟩ := Plan.singleton (p := p) (r := r) G z (by linarith) hp.le (by linarith)
  obtain ⟨b⟩ := Plan.pair (p := p) (r := r) G x y hxy.ne (ite_eq_right hxz) (ite_eq_right hyz)
    (by rw [show r x = u/2 from ite_eq_right hxz]; linarith)
    (by rw [show r y = u/2 from ite_eq_right hyz]; linarith)
  have hd : Disjoint ({z} : Finset V) {x,y} := by simp [hxz.symm,hyz.symm]
  have he : ∀ i ∈ ({z} : Finset V), ∀ j ∈ ({x,y} : Finset V), ¬G.Adj i j := by
    intro i hi j hj
    obtain rfl := mem_singleton.mp hi
    exact hz _ (mem_insert_of_mem hj)
  have hc : ∀ i ∈ ({z} : Finset V), ∀ j ∈ ({x,y} : Finset V),
      r i+r j ≤ p i + (1-p i)*p j := by
    intro i hi j hj
    have hi' := mem_singleton.mp hi
    have hj' : j ≠ z := fun e => disjoint_left.mp hd (mem_singleton.mpr e) hj
    rw [hi',hp,hr,show r j = u/2 from ite_eq_right hj']
    linarith
  simpa only [singleton_union] using (show Nonempty (Plan G p r ({z} ∪ {x,y})) from
    ⟨a.combine b hd he hc⟩)

end

end Vizing73
