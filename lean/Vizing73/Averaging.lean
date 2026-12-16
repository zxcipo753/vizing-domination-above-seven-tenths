module

public import Vizing73.TutteBerge

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V : Type}

-- A finite averaging functional, with its support recorded in the order rule.
structure Law (A : Finset V) where
  avg : (Finset V → ℚ) → ℚ
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ (f g : Finset V → ℚ), avg (fun P => f P + g P) = avg f + avg g
  mul : ∀ (c : ℚ) (f : Finset V → ℚ), avg (fun P => c * f P) = c * avg f
  mono : ∀ {f g : Finset V → ℚ}, (∀ P ⊆ A, f P ≤ g P) → avg f ≤ avg g

namespace Law
variable {A B : Finset V}

theorem congr (m : Law A) {f g : Finset V → ℚ} (h : ∀ P ⊆ A, f P = g P) :
    m.avg f = m.avg g := le_antisymm (m.mono fun P hP => (h P hP).le)
      (m.mono fun P hP => (h P hP).ge)

theorem sum (m : Law A) {I : Type} (J : Finset I) (f : I → Finset V → ℚ) :
    m.avg (fun P => ∑ i ∈ J, f i P) = ∑ i ∈ J, m.avg (f i) := by
  induction J using Finset.induction_on with
  | empty => simp [m.const]
  | @insert x J hx ih => simp only [sum_insert hx,m.add,ih]

theorem attain (m : Law A) (f : Finset V → ℚ) :
    ∃ P ⊆ A, m.avg f ≤ f P := by
  obtain ⟨P,hP,hm⟩ := exists_max_image A.powerset f ⟨∅,by simp⟩
  refine ⟨P,mem_powerset.mp hP,?_⟩
  exact (m.mono (g := fun _ => f P) fun Q hQ => hm Q (mem_powerset.mpr hQ)).trans_eq
    (m.const _)

def point (P : Finset V) (h : P ⊆ A) : Law A where
  avg f := f P
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h' := h' P h

def mix (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (r s : Law A) : Law A where
  avg f := p * r.avg f + (1-p) * s.avg f
  const c := by rw [r.const,s.const]; ring
  add f g := by rw [r.add,s.add]; ring
  mul c f := by rw [r.mul,s.mul]; ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (r.mono h) hp)
    (mul_le_mul_of_nonneg_left (s.mono h) (sub_nonneg.mpr hp'))

def join (r : Law A) (s : Law B) : Law (A ∪ B) where
  avg f := r.avg (fun P => s.avg (fun Q => f (P ∪ Q)))
  const c := by simp only [s.const,r.const]
  add f g := by simp only [s.add,r.add]
  mul c f := by simp only [s.mul,r.mul]
  mono h := r.mono fun P hP => s.mono fun Q hQ => h _ (union_subset_union hP hQ)

theorem left (r : Law A) (s : Law B) {f g : Finset V → ℚ}
    (h : ∀ P ⊆ A, ∀ Q ⊆ B, f (P ∪ Q) = g P) : (r.join s).avg f = r.avg g := by
  change r.avg (fun P => s.avg (fun Q => f (P ∪ Q))) = r.avg g
  apply r.congr
  intro P hP
  exact (s.congr (f := fun Q => f (P ∪ Q)) (g := fun _ => g P) (h P hP)).trans (s.const _)

theorem right (r : Law A) (s : Law B) {f g : Finset V → ℚ}
    (h : ∀ P ⊆ A, ∀ Q ⊆ B, f (P ∪ Q) = g Q) : (r.join s).avg f = s.avg g := by
  apply Eq.trans _ (r.const (s.avg g))
  apply r.congr
  exact fun P hP => s.congr (f := fun Q => f (P ∪ Q)) (g := g) (h P hP)

end Law

def mark (x : V) (P : Finset V) : ℚ := if x ∈ P then 1 else 0
def hit (x y : V) (P : Finset V) : ℚ := if x ∈ P ∨ y ∈ P then 1 else 0

theorem hit_comm (x y : V) : hit x y = hit y x := by
  funext P
  simp [hit,or_comm]

theorem hit_join {A B : Finset V} (r : Law A) (s : Law B) (x y : V)
    (hx : x ∉ B) (hy : y ∉ A) :
    (r.join s).avg (hit x y) = r.avg (mark x) + (1-r.avg (mark x))*s.avg (mark y) := by
  let c := s.avg (mark y)
  have h : (r.join s).avg (hit x y) =
      r.avg (fun P => c + (1-c)*mark x P) := by
    apply r.congr
    intro P hP
    have hy' : y ∉ P := fun h => hy (hP h)
    by_cases he : x ∈ P
    · have ht : s.avg (fun Q => hit x y (P ∪ Q)) = 1 := by
        apply Eq.trans _ (s.const 1)
        exact s.congr fun Q _ => by simp [hit,he]
      rw [ht]
      simp [mark,he]
    · have ht : s.avg (fun Q => hit x y (P ∪ Q)) = c := by
        apply s.congr
        intro Q hQ
        have hx' : x ∉ Q := fun h => hx (hQ h)
        simp [hit,mark,he,hx',hy']
      rw [ht]
      simp [mark,he]
  rw [h,r.add,r.const,r.mul]
  unfold c
  ring

structure Plan (G : SimpleGraph V) (p r : V → ℚ) (A : Finset V) where
  law : Law A
  marginal : ∀ x ∈ A, law.avg (mark x) = p x
  single : ∀ x ∈ A, r x ≤ p x
  double : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x + r y ≤ law.avg (hit x y)
  edge : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → 1 ≤ law.avg (hit x y)

namespace Plan
variable {G : SimpleGraph V} {A B : Finset V} {p r : V → ℚ}

def combine (a : Plan G p r A) (b : Plan G p r B) (hd : Disjoint A B)
    (he : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y)
    (hc : ∀ x ∈ A, ∀ y ∈ B, r x + r y ≤ p x + (1-p x)*p y) :
    Plan G p r (A ∪ B) := by
  have h1 {x : V} (hx : x ∈ A) : x ∉ B := disjoint_left.mp hd hx
  have h2 {x : V} (hx : x ∈ B) : x ∉ A := disjoint_left.mp hd.symm hx
  have ha {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
      (a.law.join b.law).avg (hit x y) = a.law.avg (hit x y) := by
    apply Law.left
    intro P _ Q hQ
    have nx : x ∉ Q := fun h => h1 hx (hQ h)
    have ny : y ∉ Q := fun h => h1 hy (hQ h)
    simp [hit,nx,ny]
  have hb {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
      (a.law.join b.law).avg (hit x y) = b.law.avg (hit x y) := by
    apply Law.right
    intro P hP Q _
    have nx : x ∉ P := fun h => h2 hx (hP h)
    have ny : y ∉ P := fun h => h2 hy (hP h)
    simp [hit,nx,ny]
  have hab {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
      r x+r y ≤ (a.law.join b.law).avg (hit x y) := by
    rw [hit_join _ _ _ _ (h1 hx) (h2 hy),a.marginal x hx,b.marginal y hy]
    exact hc x hx y hy
  refine ⟨a.law.join b.law,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · rw [← a.marginal x hx]
      apply Law.left
      intro P _ Q hQ
      have nx : x ∉ Q := fun h => h1 hx (hQ h)
      simp [mark,nx]
    · rw [← b.marginal x hx]
      apply Law.right
      intro P hP Q _
      have nx : x ∉ P := fun h => h2 hx (hP h)
      simp [mark,nx]
  · intro x hx
    exact (mem_union.mp hx).elim (a.single x) (b.single x)
  · intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · rw [ha hx hy]
      exact a.double _ hx _ hy hxy
    · exact hab hx hy
    · rw [hit_comm,add_comm]
      exact hab hy hx
    · rw [hb hx hy]
      exact b.double _ hx _ hy hxy
  · intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · rw [ha hx hy]
      exact a.edge _ hx _ hy hxy
    · exact (he _ hx _ hy hxy).elim
    · exact (he _ hy _ hx hxy.symm).elim
    · rw [hb hx hy]
      exact b.edge _ hx _ hy hxy

theorem singleton (G : SimpleGraph V) (x : V) (h1 : 0 ≤ p x) (h2 : p x ≤ 1)
    (h3 : r x ≤ p x) : Nonempty (Plan G p r {x}) := by
  let m : Law {x} := Law.mix (p x) h1 h2 (Law.point {x} Subset.rfl)
    (Law.point ∅ (empty_subset _))
  refine ⟨⟨m,?_,?_,?_,?_⟩⟩
  · simp [m,Law.mix,Law.point,mark]
  · simpa using h3
  · simp
  · simp

theorem pair (G : SimpleGraph V) (x y : V) (hne : x ≠ y)
    (hx : p x = 1/2) (hy : p y = 1/2) (hrx : r x ≤ 1/2) (hry : r y ≤ 1/2) :
    Nonempty (Plan G p r {x,y}) := by
  let m : Law {x,y} := Law.mix (1/2) (by norm_num) (by norm_num)
    (Law.point {x} (by simp)) (Law.point {y} (by simp))
  refine ⟨⟨m,?_,?_,?_,?_⟩⟩
  · norm_num [m,Law.mix,Law.point,mark,hne,hne.symm,hx,hy]
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv'
    · rwa [hx]
    · rw [mem_singleton.mp hv', hy]; exact hry
  · norm_num [m,Law.mix,Law.point,hit,hne,hne.symm]; constructor <;> linarith
  · norm_num [m,Law.mix,Law.point,hit,hne,hne.symm]

end Plan

end

end Vizing73
