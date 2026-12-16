module

public import Vizing73.Components
public import Vizing73.LocalSampling
public import Vizing73.CertReplay

@[expose] public section

open scoped Classical

namespace Vizing73.SpecGate

def vizing_domination_above_73_100 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    (73 / 100 : ℚ) * (domNum G : ℚ) * (domNum H : ℚ) < (domNum (cartesianProduct G H) : ℚ)

def vizing_domination_floor_succ : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    (73 * domNum G * domNum H) / 100 + 1 ≤ domNum (cartesianProduct G H)

def tutte_berge_formula : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    ∃ (M : G.Subgraph) (ν : ℕ) (X : Set V), M.IsMatching ∧ M.verts.ncard = 2*ν ∧
      (∀ N : G.Subgraph, N.IsMatching → N.verts.ncard ≤ 2*ν) ∧
      (∀ Y : Set V, (Matching.leftover G Y).oddComponents.ncard ≤ Y.ncard + (Fintype.card V-2*ν)) ∧
      (Matching.leftover G X).oddComponents.ncard = X.ncard + (Fintype.card V-2*ν)

def common_center_matching : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (Z : Finset V),
    limited G 2 Z →
    ∃ (M : (commonGraph G Z).Subgraph) (ν : ℕ), M.IsMatching ∧ M.verts.ncard = 2*ν ∧
      (∀ N : (commonGraph G Z).Subgraph, N.IsMatching → N.verts.ncard ≤ 2*ν) ∧
      need G Z + ν = Z.card

def bidirectional_coupling : Prop :=
  ∀ {e f B C d₁ d₂ x y : ℚ}, e+x ≤ C-2/25+f → f+y ≤ B-2/25+e →
    B-d₁ ≤ x → C-d₂ ≤ y → 16/100 ≤ d₁+d₂

-- These interfaces specify intermediate theorems in the graph and certificate
-- vocabulary. The native statements above are separately expanded in Audit.
def common_center_component_reduction : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {Z : Finset V},
    limited G 2 Z →
    ∀ {M : (commonGraph G Z).Subgraph} {ν : ℕ} {X : Set ↥Z},
    M.IsMatching → M.verts.ncard = 2*ν →
    (Matching.leftover (commonGraph G Z) X).oddComponents.ncard = X.ncard + (Z.card - 2*ν) →
    let C := componentTargets G Z X
    let U := Finset.univ.biUnion C
    let total := ∑ c, componentValue (C c).card
    need G Z + ν = Z.card ∧ (∀ c, C c ⊆ Z) ∧ Separated G Finset.univ C ∧
      3*need G Z + X.ncard = Z.card + total ∧
      3*need G Z ≤ Z.card + total ∧ U.card + total ≤ 3*need G U ∧
      cost G U ≤ unweighted G * gamma G

def weighted_partition_inequality : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop} {P : Finset V},
    CoversBoard G H d → mass d Finset.univ ≤ 73/100 * gamma G * gamma H →
    ∀ (p : Parts G P) (h : ℚ) {w : W → ℚ} {z M : ℚ},
    Caps G (Function.swap d) w z M → 0 ≤ z → z ≤ 1 → 0 ≤ M →
    score G H d (fun _ => 0) h P + (∑ y, p.spare H d y) / gamma H +
      (h-73/100*M)*p.delta - z*(∑ g ∈ P, repeatLoad G H d g) ≤
      gamma G * (intercept H w h - 2/25 + refund H G (Function.swap d) w)

def local_sampling_lower_bound : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {Y t L w : V → ℚ} {m : ℚ} {r s : Draw},
    LocalData G Y L t (fun _ => 0) m r →
    LocalData G Y (fun _ => 0) t (fun x => w x - L x) 0 s →
    (∀ x, 0 ≤ L x) → (∀ x, L x ≤ w x) → (∀ x, L x ≤ max 0 (3*Y x+t x)) →
    (∑ x, L x) + gamma G *
      max (r.t * unweighted G) (ratio G w - (1-s.t)*unweighted G) ≤
      peak (trial G (scaled Y) t)

def certificate_coverage_valid : Prop :=
  ∀ p q : ℚ, 0 ≤ q → q ≤ p → p ≤ 3/4 →
    ∃ b t, (b,t) ∈ Cert.entries Cert.certificate ∧
      Cert.Contains b (1000000*p) (1000000*q) ∧ Cert.leaf b t = true

end Vizing73.SpecGate
