module

public import Vizing73.KernelArithmetic

@[expose] public section

namespace Vizing73.Cert

def S : ℤ := 1000000
def T : ℤ := 3000000
def D : ℤ := 79990
def scale : ℤ := 6000000000000

structure Sampler where
  k : ℤ
  u : ℤ
  j : ℤ
  bar : ℤ
  e : ℤ
  l : ℤ

structure Direction where
  s : ℤ
  h : ℤ
  a : ℤ
  b : ℤ
  z : ℤ
  cap : ℤ
  m : ℤ
  t₀ : ℤ
  t₁ : ℤ
  first : Sampler
  second : Sampler

abbrev Polygon := List Point

def crossing (p q : Point) (v w : ℤ) : Point :=
  reducePoint ⟨w*p.x-v*q.x, w*p.y-v*q.y, w*p.d-v*q.d⟩

def clipEdges (f : Line) (p : Point) (v : ℤ) : Polygon → Polygon
  | [] => []
  | q :: qs =>
    let w := f.eval q
    let tail := clipEdges f q w qs
    let kept := if w ≥ 0 then q :: tail else tail
    if v*w < 0 then crossing p q v w :: kept else kept

def cut (ps : Polygon) (f : Line) : Polygon :=
  match ps.getLast? with
  | none => []
  | some p =>
    let qs := clipEdges f p (f.eval p) ps
    match qs with
    | _ :: _ :: _ :: _ => qs
    | _ => []

def branch (ps : Polygon) (f : Line) : List (Bool × Polygon) :=
  if ps.all (fun p => decide (0 ≤ f.eval p)) then [(true,ps)]
  else if ps.all (fun p => decide (f.eval p ≤ 0)) then [(false,ps)]
  else [(true,cut ps f), (false,cut ps f.neg)]

def bandsAux (ps : Polygon) : List (Line × ℤ) → List (ℤ × Polygon)
  | [] => [(0,ps)]
  | (f,price) :: rest =>
    let bs := branch ps f
    bs.reverse.flatMap fun b => if b.1 then bandsAux b.2 rest else [(price,b.2)]

def bands (ps : Polygon) (m : ℤ) (yAxis : Bool) : List (ℤ × Polygon) :=
  let f := fun t => if yAxis then Line.mk 0 S (-t) else Line.mk S 0 (-t)
  bandsAux ps [(f 480000,m),(f 565000,m*3/5),(f 630000,m/5)]

inductive Mode where
  | zero
  | active
  | high
  deriving DecidableEq

structure Cell where
  poly : Polygon
  f : Line
  tax : ℤ
  allowance : ℤ
  mode : Mode

def splitPlane (r : Direction) (shape : Polygon) (u x y : Line) : List Cell :=
  let ps := cut (cut shape (u.sub x)) (u.sub y)
  let f : Line := ⟨4*S+u.a,T+u.b,u.c-r.h⟩
  if ps.isEmpty then []
  else if r.m = 0 then [⟨ps,f,0,0,.zero⟩]
  else
    (bands ps r.m false).flatMap fun tax =>
    (bands tax.2 r.m true).flatMap fun lim =>
    (branch lim.2 ⟨f.a,u.b,f.c⟩).flatMap fun pos =>
    (branch pos.2 ⟨1,0,-1⟩).map fun big =>
      ⟨big.2,f,tax.1,lim.1,if big.1 then .high else if pos.1 then .active else .zero⟩

def polygons (r : Direction) : List Cell :=
  let square : Polygon := [⟨0,0,1⟩,⟨10,0,1⟩,⟨10,10,1⟩,⟨0,10,1⟩]
  let shape := cut (cut square ⟨1,1,-1⟩) ⟨T,S,-r.s⟩
  let a : Line := ⟨-2*r.a,-r.a,2*r.a-r.b⟩
  let b : Line := ⟨-r.z,-r.z,r.z⟩
  let c : Line := ⟨-3*r.z,-r.z,r.z*r.s/S⟩
  splitPlane r shape a b c ++ splitPlane r shape b a c ++
    if r.z = 0 then [] else splitPlane r shape c a b

def min6 (a b c d e f : ℤ) := min (min (min a b) (min c d)) (min e f)
def max6 (a b c d e f : ℤ) := max (max (max a b) (max c d)) (max e f)

-- The sign in the third quotient implements subtraction of a ceiling.
def debit (p : Point) (B tax t : ℤ) (s : Sampler) : ℤ :=
  let J := (T-tax)*p.y
  let A := B-tax*p.y
  let F := B-T*p.y
  let h := t*p.d
  min6 (A-2*h) (F+(3*J-6*h)*S/(2*s.k))
    (A-s.bar*p.d+(-(s.u*J))/(2*S))
    ((B-(3*t-s.bar)*p.d-s.e*(p.y-p.x))/2)
    (F+((2*S-s.j)*s.j*J*5-8*h*S*S)/(10*s.j*S))
    ((5*B-8*h-5*s.l*(p.y-p.x))/10)

def price (p : Point) (B t : ℤ) (s : Sampler) : ℤ :=
  let J := T*p.y
  let F := B-J
  let h := t*p.d
  max 0 (max6 (scale*(2*h-B)) (S*((6*h-3*J)*S-2*s.k*F))
    (3*S*(2*S*(s.bar*p.d-B)+s.u*J))
    (3*S*S*((3*t-s.bar)*p.d-B+s.e*(p.y-p.x)))
    (24*h*S*S/5-6*s.j*F*S-3*s.j*(2*S-s.j)*J)
    (3*S*S*(8*h-5*B+5*s.l*(p.y-p.x))/5))

-- Independent, division-free evaluation of the six original sampling inequalities.
def expanded (p : Point) (B tax loss gain t : ℤ) (s : Sampler) : Bool :=
  let adj := (T-tax)*p.y*scale
  let base := (B-T*p.y)*scale-loss
  let node := base+adj
  let target := t*p.d*scale
  let anchor := s.bar*p.d*scale
  let mixed := B*scale-2*loss+2*gain
  decide (node+gain ≥ 2*target) &&
  decide (2*s.k*base+3*S*adj+6*S*gain ≥ 6*S*target) &&
  decide (2*S*(node+gain-anchor) ≥ s.u*adj) &&
  decide (mixed-s.e*(p.y-p.x)*scale ≥ 3*target-anchor) &&
  decide (10*s.j*S*base+5*s.j*(2*S-s.j)*adj+10*S*S*gain ≥ 8*S*S*target) &&
  decide (5*(mixed-s.l*(p.y-p.x)*scale) ≥ 8*target)

structure Sample where
  p : Point
  loss : ℤ
  gain : ℤ
  good : Bool

def Sample.C (a : Sample) := a.loss*a.p.x - a.gain*(a.p.d-a.p.x)
def Sample.E (a : Sample) (M : ℤ) := M*a.p.x*a.p.x - a.gain*a.p.d

def computeSample (r : Direction) (c : Cell) (p : Point) : Sample :=
  let B := c.f.eval p
  let lo := debit p B c.tax r.t₀ r.first
  let fee := price p B r.t₁ r.second
  match c.mode with
  | .high =>
    let cap := min (r.z*p.d) (r.cap*p.x)*scale
    ⟨p,0,cap,decide (0 ≤ lo ∧ fee ≤ cap)⟩
  | .zero => ⟨p,0,0,decide (0 ≤ lo ∧ fee = 0)⟩
  | .active =>
    let loss := min (min lo (B-T*p.y)) (c.allowance*p.x)*scale
    let a : Sample := ⟨p,loss,fee,true⟩
    { a with good := decide (0 ≤ loss ∧ fee ≤ r.z*scale*p.x ∧
        0 ≤ a.C ∧ 0 ≤ a.E (r.cap*scale)) }

-- Keep the inequalities needed by interpolation separate from the quotient search.
def certified (r : Direction) (c : Cell) (a : Sample) : Bool :=
  let p := a.p
  let B := c.f.eval p
  decide (0 < p.d ∧ 0 ≤ a.loss ∧ 0 ≤ a.gain) &&
  expanded p B c.tax a.loss 0 r.t₀ r.first &&
  expanded p B 0 0 a.gain r.t₁ r.second &&
  match c.mode with
  | .zero => decide (a.loss = 0 ∧ a.gain = 0)
  | .high => decide (p.d ≤ p.x ∧ a.loss = 0 ∧ a.gain ≤ r.z*p.d*scale ∧
      a.gain ≤ r.cap*p.x*scale)
  | .active => decide (p.x ≤ p.d ∧ a.loss ≤ (B-T*p.y)*scale ∧
      a.loss ≤ c.allowance*p.x*scale ∧ a.gain ≤ r.z*p.x*scale ∧
      0 ≤ a.C ∧ 0 ≤ a.E (r.cap*scale))

def statsAt (r : Direction) (c : Cell) (p : Point) : Sample :=
  let a := computeSample r c p
  ⟨p,a.loss,a.gain,a.good⟩

def verified (r : Direction) (c : Cell) (p : Point) : Bool :=
  let a := statsAt r c p
  a.good && certified r c a

def edgeOK (M : ℤ) (a b : Sample) : Bool :=
  quadOK a.C (a.loss*b.p.x+b.loss*a.p.x-a.gain*(b.p.d-b.p.x)-b.gain*(a.p.d-a.p.x)) b.C &&
  quadOK (a.E M) (2*M*b.p.x*a.p.x-a.gain*b.p.d-b.gain*a.p.d) (b.E M)

def midpoint (p q : Point) : Point :=
  reducePoint ⟨p.x*q.d+q.x*p.d, p.y*q.d+q.y*p.d, 2*p.d*q.d⟩

def checkEdge (r : Direction) (c : Cell) : ℕ → Sample → Sample → Bool
  | 0, a, b => edgeOK (r.cap*scale) a b
  | n+1, a, b =>
    edgeOK (r.cap*scale) a b ||
      (let m := statsAt r c (midpoint a.p b.p)
       verified r c (midpoint a.p b.p) && checkEdge r c n a m && checkEdge r c n m b)

def onDomain (r : Direction) (c : Cell) (p : Point) : Bool :=
  let bonus := max (r.a*(2*p.d-2*p.x-p.y)-r.b*p.d)
    (max (r.z*(p.d-p.y-p.x)) ((r.z*r.s/S)*p.d-r.z*(3*p.x+p.y)))
  decide (0 < p.d ∧ 0 ≤ p.x ∧ p.x ≤ 10*p.d ∧ 0 ≤ p.y ∧ p.y ≤ 10*p.d ∧
    p.x+p.y ≥ p.d ∧ (3*p.x+p.y)*S ≥ r.s*p.d ∧
    c.f.eval p = 4*S*p.x+T*p.y-r.h*p.d+bonus)

def cyclicPairs {α : Type} (xs : List α) : List (α × α) :=
  match xs.getLast? with
  | none => []
  | some x => (x :: xs).zip xs

-- The vertical ray through a query point only depends on the supporting line
-- and the abscissa of each signed endpoint. Internal endpoints cancel even
-- when a single long side faces several shorter sides.
structure Event where
  p : Point
  dx : ℤ
  dy : ℤ

def event (p q : Point) : Event :=
  ⟨p,q.x*p.d-p.x*q.d,q.y*p.d-p.y*q.d⟩

def ignoreEvent (s : ℤ) (e : Event) : Bool :=
  decide (e.dx = 0 ∨ 10*e.p.d ≤ e.p.x ∨ (e.p.y = 0 ∧ e.dy = 0) ∨
    (e.p.x+e.p.y = e.p.d ∧ e.dy = -e.dx) ∨
    ((3*e.p.x+e.p.y)*S = s*e.p.d ∧ e.dy = -3*e.dx))

def sameEvent (e f : Event) : Bool :=
  decide (e.p.x = f.p.x ∧ e.p.y = f.p.y ∧ e.p.d = f.p.d ∧
    e.dx ≠ 0 ∧ f.dx ≠ 0 ∧ e.dy*f.dx = f.dy*e.dx)

def consume (e : Event) : List Event → Option (List Event)
  | [] => none
  | f :: fs => if sameEvent e f then some fs else (consume e fs).map (f :: ·)

def balance : List Event → List Event → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys =>
    match consume x ys with
    | none => false
    | some zs => balance xs zs

def starts (c : Cell) := (cyclicPairs c.poly).map fun e => event e.1 e.2
def ends (c : Cell) := (cyclicPairs c.poly).map fun e => event e.2 e.1
def topEvent : Event := ⟨⟨0,10,1⟩,1,0⟩

def checkBalance (s : ℤ) (cs : List Cell) :=
  balance ((cs.flatMap ends).filter fun e => !ignoreEvent s e)
    (topEvent :: (cs.flatMap starts).filter fun e => !ignoreEvent s e)

def gridStep (m x d : ℤ) : ℤ :=
  if S*x < 480000*d then m else if S*x < 565000*d then 3*m/5
  else if S*x < 630000*d then m/5 else 0

def gridLeft (m x d : ℤ) : ℤ :=
  if S*x ≤ 480000*d then m else if S*x ≤ 565000*d then 3*m/5
  else if S*x ≤ 630000*d then m/5 else 0

def checkBand (r : Direction) (c : Cell) (p : Point) : Bool :=
  decide (gridStep r.m p.x p.d ≤ c.tax ∧ c.allowance ≤ gridLeft r.m p.y p.d ∧
    (c.mode = .active → p.x ≤ p.d) ∧ (c.mode = .high → p.d ≤ p.x))

def checkPlane (r : Direction) (c : Cell) : Bool :=
  let u := c.f.a-4*S
  let v := c.f.b-T
  let w := c.f.c+r.h
  decide ((u = -2*r.a ∧ v = -r.a ∧ w = 2*r.a-r.b) ∨
    (u = -r.z ∧ v = -r.z ∧ w = r.z) ∨
    (u = -3*r.z ∧ v = -r.z ∧ w*S ≤ r.z*r.s))

def checkSides (r : Direction) (c : Cell) : Bool :=
  if c.mode = .active then
    (cyclicPairs c.poly).all fun e => checkEdge r c 16 (statsAt r c e.1) (statsAt r c e.2)
  else true

def checkCell (r : Direction) (c : Cell) : Bool :=
  !c.poly.isEmpty && checkPlane r c && c.poly.all (onDomain r c) &&
    c.poly.all (checkBand r c) && c.poly.all (verified r c) && checkSides r c

-- Twice the signed area, as an unreduced integer fraction.
def addFrac (x y : ℤ × ℤ) : ℤ × ℤ := (x.1*y.2+x.2*y.1, x.2*y.2)

def area2 (c : Cell) : ℤ × ℤ :=
  (cyclicPairs c.poly).foldl (fun a e =>
    addFrac a (e.1.x*e.2.y-e.1.y*e.2.x,e.1.d*e.2.d)) (0,1)

def areaOK (s : ℤ) (cs : List Cell) : Bool :=
  let areas := cs.map area2
  let a := areas.foldl addFrac (0,1)
  areas.all (fun x => decide (0 ≤ x.1 ∧ 0 < x.2)) &&
    decide (2*S*S*a.1 = (397*S*S+2*s*S-s*s)*a.2)

def checkSampler (s : Sampler) (m : ℤ) : Bool :=
  decide (2*S ≤ s.k ∧ s.k ≤ T ∧ 0 ≤ s.u ∧ s.u ≤ S ∧ S ≤ 2*s.j ∧ 2*s.j ≤ 2*S ∧
    T*S-(T-m)*s.u ≤ s.e*S ∧ T+3*m ≤ 4*s.l ∧ max s.e s.l ≤ 2*S)

def checkParams (r : Direction) : Bool :=
  decide (S ≤ r.a ∧ r.a ≤ 2*S ∧ 0 ≤ r.b ∧ 0 ≤ r.z ∧ r.z ≤ 700000 ∧ 0 ≤ r.cap ∧
    0 ≤ r.m ∧ r.m ≤ 500000 ∧ r.m % 5 = 0 ∧ (r.m = 0 → r.z = 0 ∧ r.cap = 0) ∧
    0 ≤ r.t₀ ∧ r.t₀ ≤ S ∧ 0 ≤ r.t₁ ∧ r.t₁ ≤ S ∧ 1500000 ≤ r.s ∧ r.s ≤ r.h ∧ r.h ≤ T) &&
  checkSampler r.first r.m && checkSampler r.second 0

def tailBounds (s : Sampler) : Bool :=
  decide (-1000000 ≤ s.bar ∧ s.bar ≤ 2000000 ∧ 0 ≤ s.e ∧ s.e ≤ 1300000 ∧
    0 ≤ s.l ∧ s.l ≤ 1300000)

def checkLocal (r : Direction) : Bool :=
  let cs := polygons r
  checkParams r && !cs.isEmpty && cs.all (checkCell r) && (areaOK r.s cs && checkBalance r.s cs && tailBounds r.first && tailBounds r.second)

def checkTransfer (x y : ℤ) (r : Direction) : Bool :=
  let g := T-2*x
  decide (r.s = T-2*y ∧ r.a*(2*x-D) ≤ r.b*2*g ∧
    r.a*((3*g-4*S)*2*r.s+max 0 (2*y-D)*S) ≤ 2*g*S*2*r.s ∧
    r.a*365*S ≤ 2*g*(100*r.h-73*r.cap))

structure Box where
  l : ℤ
  x : ℤ
  j : ℤ
  y : ℤ
  deriving DecidableEq

inductive Test where
  | small
  | direct (r : Direction)
  | paired (r w : Direction)

def deficit (l x : ℤ) (r w : Direction) : ℤ :=
  max ((T-w.h)*S-2*l*r.t₀) (2*x*(S-r.t₁))

def terminal (b : Box) : Test → Bool
  | .small => decide (2*b.y ≤ D)
  | .direct r => checkTransfer b.x b.y r &&
    decide (r.h = r.s ∧ r.z = 0 ∧ r.cap = 0 ∧ r.m = 0 ∧
      (2*b.y-D)*S < 2*b.l*r.t₀) && checkLocal r
  | .paired r w => checkTransfer b.x b.y r && checkTransfer b.y b.x w &&
    decide (r.z = w.z ∧ r.cap = w.cap ∧
      100*(deficit b.l b.x r w + deficit b.j b.y w r) < 16*S*S) &&
    checkLocal r && checkLocal w

def leaf (b : Box) (t : Test) : Bool :=
  decide (0 ≤ b.l ∧ b.l < b.x ∧ b.x ≤ 750000 ∧ 0 ≤ b.j ∧ b.j < b.y ∧ b.y ≤ b.x) &&
    terminal b t

end Vizing73.Cert
