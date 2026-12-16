module

public import Vizing73.PolygonCert

@[expose] public section

namespace Vizing73.Cert

inductive Tree where
  | tip (box : Box) (test : Test)
  | fork (left right : Tree)

def rootBox : Box := ⟨0,750000,0,750000⟩

def children (b : Box) : Box × Box :=
  if b.y-b.j ≤ b.x-b.l then
    let t := (b.l+b.x)/2
    (⟨b.l,t,b.j,min t b.y⟩, ⟨t,b.x,b.j,b.y⟩)
  else
    let t := (b.j+b.y)/2
    (⟨b.l,b.x,b.j,t⟩, ⟨b.l,b.x,t,b.y⟩)

def replay (b : Box) : Tree → Bool
  | .tip c t => decide (b = c) && leaf c t
  | .fork u v =>
    replay (children b).1 u && replay (children b).2 v

def entries : Tree → List (Box × Test)
  | .tip c t => [(c,t)]
  | .fork u v => entries u ++ entries v

def Contains (b : Box) (p q : ℚ) : Prop :=
  b.l ≤ p ∧ p ≤ b.x ∧ b.j ≤ q ∧ q ≤ b.y

theorem split_covers (b : Box) (p q : ℚ) (hpq : q ≤ p) (h : Contains b p q) :
    Contains (children b).1 p q ∨ Contains (children b).2 p q := by
  obtain ⟨hl,hx,hj,hy⟩ := h
  unfold children
  split
  · let t := (b.l+b.x)/2
    rcases le_total p (t : ℚ) with hu | hu
    · left
      refine ⟨hl,hu,hj,?_⟩
      change q ≤ ((min t b.y : ℤ) : ℚ)
      rcases min_choice t b.y with ht | ht
      · rw [ht]
        exact hpq.trans hu
      · rw [ht]
        exact hy
    · exact Or.inr ⟨hu,hx,hj,hy⟩
  · let t := (b.j+b.y)/2
    rcases le_total q (t : ℚ) with hv | hv
    · exact Or.inl ⟨hl,hx,hj,hv⟩
    · exact Or.inr ⟨hl,hx,hv,hy⟩

theorem replay_sound (tree : Tree) (b : Box) (h : replay b tree = true)
    (p q : ℚ) (hpq : q ≤ p) (hb : Contains b p q) :
    ∃ c t, (c,t) ∈ entries tree ∧ Contains c p q ∧ leaf c t = true := by
  induction tree generalizing b with
  | tip c t =>
    rw [replay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl,ht⟩ := h
    exact ⟨_,t,List.mem_singleton_self _,hb,ht⟩
  | fork u v ihu ihv =>
    rw [replay, Bool.and_eq_true] at h
    rcases split_covers b p q hpq hb with hu | hv
    · obtain ⟨c,t,hct,hb',ht⟩ := ihu _ h.1 hu
      exact ⟨c,t,List.mem_append.mpr (.inl hct),hb',ht⟩
    · obtain ⟨c,t,hct,hb',ht⟩ := ihv _ h.2 hv
      exact ⟨c,t,List.mem_append.mpr (.inr hct),hb',ht⟩

theorem replay_fork {u v : Tree} {b : Box}
    (hl : replay (children b).1 u = true) (hr : replay (children b).2 v = true) :
    replay b (.fork u v) = true := by
  rw [replay, hl, hr, Bool.and_self]

end Vizing73.Cert
