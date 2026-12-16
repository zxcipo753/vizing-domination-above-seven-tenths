module

public import Vizing73.Averaging
public import Vizing73.SamplingTest

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset V}

def Lone (G : SimpleGraph V) (C : Finset V) (x : V) := ∀ y ∈ C, ¬G.Adj x y

def outside (G : SimpleGraph V) (C : Finset V) (x : V) := openNbhd G x \ C

def share (G : SimpleGraph V) (C : Finset V) (w t b p r : V → ℚ) (x : V) :=
  (if Lone G C x then p x else 1)*w x + p x*t x + b x +
    r x * ∑ z ∈ outside G C x, w z

def trial (G : SimpleGraph V) (w t : V → ℚ) (P : Finset V) :=
  (∑ z ∈ closedNbhdSet G P, w z) + ∑ x ∈ P, t x

def claim (G : SimpleGraph V) (C : Finset V) (p r : V → ℚ) (z : V) :=
  (if z ∈ C then (if Lone G C z then p z else 1) else 0) +
    ∑ x ∈ C, if z ∈ outside G C x then r x else 0

theorem mark_block (x z : V) (hx : x ∈ closedNbhd G z) (P : Finset V) (hp : x ∈ P) :
    z ∈ closedNbhdSet G P := mem_biUnion.mpr ⟨x,hp,mem_closedNbhd_symm.mp hx⟩

theorem Plan.reach {p r : V → ℚ} (a : Plan G p r C) (hc : limited G 2 C) (z : V) :
    claim G C p r z ≤ a.law.avg (fun P => mark z (closedNbhdSet G P)) := by
  have h1 (x : V) (hx : x ∈ closedNbhd G z) (h : x ∈ C) :
      p x ≤ a.law.avg (fun P => mark z (closedNbhdSet G P)) := by
    rw [← a.marginal x h]
    apply a.law.mono
    intro P _
    by_cases e : x ∈ P
    · simp [mark,e,mark_block x z hx P e]
    · simp only [mark,ite_eq_right e]
      split <;> norm_num
  have h2 (x y : V) (hx : x ∈ closedNbhd G z) (hy : y ∈ closedNbhd G z) :
      a.law.avg (hit x y) ≤ a.law.avg (fun P => mark z (closedNbhdSet G P)) := by
    apply a.law.mono
    intro P _
    unfold hit mark
    split
    next h =>
      have h' := h.elim (mark_block x z hx P) (mark_block y z hy P)
      simp [h']
    next => split <;> norm_num
  unfold claim
  by_cases hz : z ∈ C
  · simp only [hz,ite_true,outside,mem_sdiff,not_true_eq_false,and_false,ite_false,sum_const_zero,
      add_zero]
    split
    · exact h1 z (self_mem_closedNbhd z) hz
    next hn =>
      unfold Lone at hn
      push Not at hn
      obtain ⟨x,hx,he⟩ := hn
      exact (a.edge _ hz _ hx he).trans
        (h2 z x (self_mem_closedNbhd z) (mem_closedNbhd.mpr (Or.inr he)))
  rw [ite_eq_right hz,zero_add,← sum_filter]
  have he : C.filter (fun x => z ∈ outside G C x) = C ∩ closedNbhd G z := by
    ext x
    rw [mem_filter,mem_inter]
    refine and_congr_right fun hx => ?_
    have hne : x ≠ z := by rintro rfl; exact hz hx
    simp only [outside,mem_sdiff,mem_openNbhd,mem_closedNbhd,hne,hz,false_or,
      not_false_eq_true,and_true]
    exact ⟨fun h => h.symm,fun h => h.symm⟩
  rw [he]
  let I := C ∩ closedNbhd G z
  have hf : I.card ≤ 2 := hc z
  rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 by omega) with h | h | h
  · have h0 : C ∩ closedNbhd G z = ∅ := card_eq_zero.mp h
    rw [h0,sum_empty]
    apply le_trans (a.law.const 0).ge
    apply a.law.mono
    intro P _
    unfold mark
    split <;> norm_num
  · obtain ⟨x,hx⟩ := card_eq_one.mp h
    have hm : x ∈ I := by simp [hx]
    change (∑ i ∈ I, r i) ≤ _
    rw [hx,sum_singleton]
    obtain ⟨ha,hb⟩ := mem_inter.mp hm
    exact (a.single x ha).trans (h1 x hb ha)
  · obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp h
    have hx : x ∈ I := by simp [hxy]
    have hy : y ∈ I := by simp [hxy]
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
    change (∑ i ∈ I, r i) ≤ _
    rw [hxy,sum_pair hne]
    exact (a.double _ hx1 _ hy1 hne).trans (h2 _ _ hx2 hy2)

theorem plan_selection {p r : V → ℚ} (a : Plan G p r C) (hc : limited G 2 C)
    (w t b : V → ℚ) (hw : ∀ z, 0 ≤ w z) :
    ∃ P ⊆ C, (∑ x ∈ C, share G C w t b p r x) ≤ trial G w t P + ∑ x ∈ C, b x := by
  let F := fun P : Finset V =>
    (∑ z, w z * mark z (closedNbhdSet G P)) + ∑ x ∈ C, t x * mark x P
  obtain ⟨P,hP,hm⟩ := a.law.attain F
  have hEq : F P = trial G w t P := by
    have hs : C.filter (· ∈ P) = P := filter_mem_eq_of_subset hP
    simp only [F,trial,mark,mul_ite,mul_one,mul_zero,← sum_filter,hs]
    simp
  rw [hEq] at hm
  refine ⟨P,hP,le_trans ?_ (add_le_add_left hm _)⟩
  unfold F
  rw [a.law.add,a.law.sum _ (fun z Q => w z * mark z (closedNbhdSet G Q)),
    a.law.sum _ (fun x Q => t x * mark x Q)]
  simp only [a.law.mul]
  have h1 : (∑ z, w z * claim G C p r z) ≤
      ∑ z, w z * a.law.avg (fun Q => mark z (closedNbhdSet G Q)) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (a.reach hc z) (hw z)
  have h2 : (∑ x ∈ C, t x * a.law.avg (mark x)) = ∑ x ∈ C, p x*t x :=
    sum_congr rfl fun x hx => by rw [a.marginal x hx,mul_comm]
  have h3 : (∑ z, w z * claim G C p r z) =
      (∑ x ∈ C, (if Lone G C x then p x else 1)*w x) +
      ∑ x ∈ C, r x * ∑ z ∈ outside G C x, w z := by
    simp only [claim,mul_add,sum_add_distrib]
    congr 1
    · have he (z : V) : w z * (if z ∈ C then (if Lone G C z then p z else 1) else 0) =
          if z ∈ C then (if Lone G C z then p z else 1)*w z else 0 := by
        by_cases hz : z ∈ C
        · rw [ite_eq_left hz,ite_eq_left hz,mul_comm]
        · rw [ite_eq_right hz,ite_eq_right hz,mul_zero]
      simp only [he,← sum_filter,filter_mem_eq_of_subset (subset_univ C)]
    · simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      have he (z : V) : w z * (if z ∈ outside G C x then r x else 0) =
          if z ∈ outside G C x then r x*w z else 0 := by
        split <;> simp [mul_comm]
      simp only [he,← sum_filter,filter_mem_eq_of_subset (subset_univ (outside G C x))]
  rw [h3] at h1
  rw [h2]
  simp only [share,sum_add_distrib]
  linarith only [h1]

theorem unique_neighbor (hc : limited G 2 C) {x y : V} (hx : x ∈ C) (hy : y ∈ C)
    (e : G.Adj x y) (z : V) (hz : z ∈ C) (ez : G.Adj x z) : z = y := by
  by_contra hne
  exact (hc x).not_gt (two_lt_card_iff.mpr ⟨x,y,z,
    mem_inter.mpr ⟨hx,self_mem_closedNbhd x⟩,
    mem_inter.mpr ⟨hy,mem_closedNbhd.mpr (Or.inr e)⟩,
    mem_inter.mpr ⟨hz,mem_closedNbhd.mpr (Or.inr ez)⟩,e.ne,ez.ne,Ne.symm hne⟩)

-- A property established at isolates and on each matched pair can be summed.
theorem sum_blocks (hc : limited G 2 C) (f : V → ℚ) (v : ℚ)
    (h1 : ∀ x ∈ C, Lone G C x → v ≤ f x)
    (h2 : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → 2*v ≤ f x+f y) :
    size C * v ≤ ∑ x ∈ C, f x := by
  let mate := fun x => if h : ∃ y ∈ C, G.Adj x y then h.choose else x
  have hm {x y : V} (hx : x ∈ C) (hy : y ∈ C) (e : G.Adj x y) : mate x = y := by
    have he : ∃ z ∈ C, G.Adj x z := ⟨y,hy,e⟩
    simp only [mate,dite_eq_left he]
    exact unique_neighbor hc hx hy e _ he.choose_spec.1 he.choose_spec.2
  have ht (x : V) (hx : x ∈ C) : mate x ∈ C ∧ mate (mate x) = x ∧
      2*v ≤ f x + f (mate x) := by
    by_cases h : ∃ y ∈ C, G.Adj x y
    · obtain ⟨y,hy,e⟩ := h
      rw [hm hx hy e]
      exact ⟨hy,hm hy hx e.symm,h2 _ hx _ hy e⟩
    have he : mate x = x := dite_eq_right h
    rw [he,he]
    exact ⟨hx,rfl,by linarith [h1 x hx fun y hy e => h ⟨y,hy,e⟩]⟩
  have he : (∑ x ∈ C, f (mate x)) = ∑ x ∈ C, f x := by
    apply sum_bij' (fun x _ => mate x) (fun x _ => mate x)
    · exact fun x hx => (ht x hx).1
    · exact fun x hx => (ht x hx).1
    · exact fun x hx => (ht x hx).2.1
    · exact fun x hx => (ht x hx).2.1
    · exact fun _ _ => rfl
  have hs := sum_le_sum (s := C) fun x hx => (ht x hx).2.2
  rw [sum_add_distrib,he,sum_const,nsmul_eq_mul] at hs
  unfold size
  linarith

end

end Vizing73
