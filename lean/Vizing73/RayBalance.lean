module

public import Vizing73.SamplingTest

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Vizing73.Cert

def Point.X (p : Point) : ℚ := p.x / (p.d : ℚ)
def Point.Y (p : Point) : ℚ := p.y / (p.d : ℚ)
def Event.slope (e : Event) : ℚ := e.dy / (e.dx : ℚ)
def Event.height (e : Event) (u : ℚ) := e.p.Y + e.slope * (u-e.p.X)

def weight (u v : ℚ) (e : Event) : ℚ :=
  if e.dx ≠ 0 ∧ e.p.X ≤ u ∧ v < e.height u then 1 else 0

def total {α : Type} (f : α → ℚ) (xs : List α) := (xs.map f).sum

theorem total_cons {α : Type} (f : α → ℚ) (x : α) (xs : List α) :
    total f (x :: xs) = f x + total f xs := by simp [total]

theorem total_nonpos {α : Type} (f : α → ℚ) (xs : List α) (h : ∀ x ∈ xs, f x ≤ 0) :
    total f xs ≤ 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons]
    exact add_nonpos (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

theorem total_zero {α : Type} (f : α → ℚ) (xs : List α) (h : ∀ x ∈ xs, f x = 0) :
    total f xs = 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons,h x (.head _),ih (fun y hy => h y (.tail _ hy)),add_zero]

theorem sameEvent_sound {e f : Event} (h : sameEvent e f = true) (u v : ℚ) :
    weight u v e = weight u v f := by
  rw [sameEvent,decide_eq_true_eq] at h
  obtain ⟨hx,hy,hd,h1,h2,h3⟩ := h
  have hp : e.p = f.p := Point.ext hx hy hd
  have he : e.slope = f.slope := by
    apply (div_eq_div_iff (by exact_mod_cast h1 : (e.dx : ℚ) ≠ 0)
      (by exact_mod_cast h2 : (f.dx : ℚ) ≠ 0)).mpr
    exact_mod_cast h3
  simp [weight,Event.height,h1,h2,hp,he]

theorem consume_sound (u v : ℚ) (x : Event) (ys zs : List Event)
    (h : consume x ys = some zs) : total (weight u v) ys = weight u v x + total (weight u v) zs := by
  induction ys generalizing zs with
  | nil => simp [consume] at h
  | cons y ys ih =>
    rw [consume] at h
    split at h
    next he =>
      obtain rfl := Option.some.inj h
      rw [total_cons,sameEvent_sound he]
    next =>
      cases hc : consume x ys with
      | none => simp [hc] at h
      | some ws =>
        rw [hc,Option.map_some] at h
        obtain rfl := Option.some.inj h
        rw [total_cons,total_cons,ih _ hc,add_left_comm]

theorem balance_sound (u v : ℚ) (xs ys : List Event) (h : balance xs ys = true) :
    total (weight u v) xs = total (weight u v) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [balance,total]
  | cons x xs ih =>
    rw [balance] at h
    cases hc : consume x ys with
    | none => simp [hc] at h
    | some zs =>
      rw [hc] at h
      rw [total_cons,consume_sound u v x ys zs hc,ih _ h]

structure Query (s : ℤ) (u v : ℚ) : Prop where
  hu : 0 ≤ u
  hv : 0 ≤ v
  ux : u < 10
  vy : v < 10
  sum : 1 ≤ u+v
  plane : micro s ≤ 3*u+v

theorem ignored_zero {s : ℤ} {u v : ℚ} (q : Query s u v) (e : Event)
    (hd : 0 < e.p.d) (h : ignoreEvent s e = true) : weight u v e = 0 := by
  apply ite_eq_right
  rintro ⟨hx,hu,hv⟩
  rw [ignoreEvent,decide_eq_true_eq] at h
  have hd' : (0 : ℚ) < e.p.d := by exact_mod_cast hd
  have hx' : (e.dx : ℚ) ≠ 0 := by exact_mod_cast hx
  unfold Event.height at hv
  rcases h with h | h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hx h
  · have ht : 10 ≤ e.p.X := (le_div_iff₀ hd').mpr (by exact_mod_cast h)
    exact q.ux.not_ge (ht.trans hu)
  · simp [Point.Y,Event.slope,h1,h2] at hv
    exact q.hv.not_gt hv
  · have hy : e.p.X + e.p.Y = 1 := by
      unfold Point.X Point.Y
      rw [← add_div,div_eq_iff hd'.ne',one_mul]
      exact_mod_cast h1
    rw [show e.slope = -1 by
      unfold Event.slope; rw [h2,Int.cast_neg,neg_div,div_self hx']] at hv
    linarith [q.sum]
  · have hy : 3*e.p.X + e.p.Y = micro s := by
      unfold Point.X Point.Y micro
      rw [← mul_div_assoc,← add_div,div_eq_div_iff hd'.ne' (by norm_num)]
      unfold S at h1
      exact_mod_cast h1
    have ha : e.slope = -3 := by
      apply (div_eq_iff hx').mpr
      exact_mod_cast h2
    rw [ha] at hv
    linarith [q.plane]

theorem filtered_weight {s : ℤ} {u v : ℚ} (q : Query s u v) (xs : List Event)
    (h : ∀ e ∈ xs, 0 < e.p.d) :
    total (weight u v) (xs.filter fun e => !ignoreEvent s e) = total (weight u v) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hi := ih fun y hy => h y (.tail _ hy)
    cases he : ignoreEvent s x with
    | true =>
      simp only [List.filter_cons,he,Bool.not_true,Bool.false_eq_true,ite_false,hi,total_cons,
        ignored_zero q x (h x (.head _)) he,zero_add]
    | false => simp only [List.filter_cons,he,Bool.not_false,ite_true,total_cons,hi]

theorem cyclic_mem {α : Type} {l : List α} {e : α × α} (h : e ∈ cyclicPairs l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  rcases e with ⟨a,b⟩
  change a ∈ l ∧ b ∈ l
  unfold cyclicPairs at h
  split at h
  · contradiction
  next x hx =>
    obtain ⟨h1,h2⟩ := List.of_mem_zip h
    refine ⟨?_,h2⟩
    rcases List.mem_cons.mp h1 with he | he
    · rw [he]
      exact List.mem_of_getLast? hx
    exact he

def winding (u v : ℚ) (c : Cell) :=
  total (weight u v) (ends c) - total (weight u v) (starts c)

theorem cell_exists {s : ℤ} {u v : ℚ} (q : Query s u v) (cs : List Cell)
    (hd : ∀ c ∈ cs, ∀ p ∈ c.poly, 0 < p.d)
    (h : checkBalance s cs = true) : ∃ c ∈ cs, winding u v c ≠ 0 := by
  unfold checkBalance at h
  have hf := balance_sound u v _ _ h
  have hs : ∀ e ∈ cs.flatMap starts, 0 < e.p.d := by
    intro e he
    obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp he
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    exact hd c hc _ (cyclic_mem ha').1
  have he : ∀ e ∈ cs.flatMap ends, 0 < e.p.d := by
    intro e he
    obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp he
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    exact hd c hc _ (cyclic_mem ha').2
  have ht : weight u v topEvent = 1 := by
    norm_num [topEvent,weight,Point.X,Point.Y,Event.height,Event.slope,q.hu,q.vy]
  rw [filtered_weight q _ he,total_cons,ht,filtered_weight q _ hs] at hf
  by_contra! hn
  have htotal (l : List Cell) (hh : ∀ c ∈ l, winding u v c = 0) :
      total (weight u v) (l.flatMap ends) = total (weight u v) (l.flatMap starts) := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      have h1 := sub_eq_zero.mp (hh c (.head _))
      have h2 := ih (fun a ha => hh a (.tail _ ha))
      simp only [List.flatMap_cons,total,List.map_append,List.sum_append] at h1 h2 ⊢
      rw [h1,h2]
  linarith [htotal cs hn]

end Vizing73.Cert
