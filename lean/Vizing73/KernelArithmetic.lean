module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic

@[expose] public section

namespace Vizing73.Cert

-- Returning one on exhaustion makes the reduction exact for any amount of fuel.
def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n+1, a, b => if b = 0 then (if a = 0 then 1 else a) else gcdFuel n b (a % b)

theorem gcdFuel_pos (n a b : ℕ) : 0 < gcdFuel n a b := by
  induction n generalizing a b with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [gcdFuel]
    split
    · split <;> omega
    · exact ih _ _

theorem gcdFuel_dvd (n a b : ℕ) : gcdFuel n a b ∣ a ∧ gcdFuel n a b ∣ b := by
  induction n generalizing a b with
  | zero => exact ⟨one_dvd _, one_dvd _⟩
  | succ n ih =>
    rw [gcdFuel]
    split
    · subst b
      split
      · exact ⟨one_dvd _, one_dvd _⟩
      · exact ⟨dvd_refl _, dvd_zero _⟩
    · obtain ⟨hb, hm⟩ := ih b (a % b)
      refine ⟨?_,hb⟩
      simpa only [Nat.mod_add_div] using dvd_add hm (dvd_mul_of_dvd_left hb (a/b))

@[ext] structure Point where
  x : ℤ
  y : ℤ
  d : ℤ

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ

def Line.eval (f : Line) (p : Point) := f.a*p.x + f.b*p.y + f.c*p.d
def Line.neg (f : Line) : Line := ⟨-f.a, -f.b, -f.c⟩
def Line.sub (f g : Line) : Line := ⟨f.a-g.a, f.b-g.b, f.c-g.c⟩

def divisor (p : Point) : ℕ := gcdFuel 64 (gcdFuel 64 p.x.natAbs p.y.natAbs) p.d.natAbs

def signedDivisor (p : Point) : ℤ :=
  if p.d < 0 then -(divisor p : ℤ) else (divisor p : ℤ)

def reducePoint (p : Point) : Point :=
  let g := signedDivisor p
  ⟨p.x / g, p.y / g, p.d / g⟩

lemma reducePoint_exact (p : Point) :
    let g := signedDivisor p
    g ≠ 0 ∧ g * (reducePoint p).x = p.x ∧ g * (reducePoint p).y = p.y ∧
    g * (reducePoint p).d = p.d := by
  have hp : 0 < divisor p := gcdFuel_pos _ _ _
  have hd : divisor p ∣ gcdFuel 64 p.x.natAbs p.y.natAbs ∧ divisor p ∣ p.d.natAbs :=
    gcdFuel_dvd _ _ _
  have hp' : (divisor p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have h (x : ℤ) (hx : divisor p ∣ x.natAbs) :
      signedDivisor p * (x / signedDivisor p) = x := by
    have h' : (divisor p : ℤ) ∣ x := by
      rw [← Int.dvd_natAbs]
      exact_mod_cast hx
    apply Int.mul_ediv_cancel'
    unfold signedDivisor
    split <;> simp [h']
  obtain ⟨hx, hy⟩ := gcdFuel_dvd 64 p.x.natAbs p.y.natAbs
  refine ⟨?_, h _ (hd.1.trans hx), h _ (hd.1.trans hy), h _ hd.2⟩
  unfold signedDivisor
  split
  · exact neg_ne_zero.mpr hp'
  · exact hp'

def quadOK (a b c : ℤ) : Bool := decide (0 ≤ b ∨ b*b ≤ 4*a*c)

-- The discriminant test works over the rationals, including a zero leading term.
theorem quadOK_sound (a b c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : quadOK a b c = true) (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (a : ℚ)*u^2 + b*u*v + c*v^2 := by
  have ha' : 0 ≤ (a : ℚ) := by exact_mod_cast ha
  have hc' : 0 ≤ (c : ℚ) := by exact_mod_cast hc
  have h' : 0 ≤ b ∨ b*b ≤ 4*a*c := of_decide_eq_true h
  rcases h' with hb | hb
  · have hb' : 0 ≤ (b : ℚ) := by exact_mod_cast hb
    positivity
  have hd : (b : ℚ)*b ≤ 4*(a : ℚ)*(c : ℚ) := by exact_mod_cast hb
  rcases ha'.eq_or_lt with he | hp
  · have h0 : (b : ℚ) = 0 := by nlinarith
    rw [h0]
    positivity
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℚ) < 4*(a : ℚ) by positivity)
  nlinarith only [sq_nonneg (2*(a : ℚ)*u + b*v),
    mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

end Vizing73.Cert
