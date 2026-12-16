module

public import Vizing73.Main

@[expose] public section

open scoped Classical

namespace Vizing73.Audit

theorem spec_gate_vizing_domination_above_73_100 :
    SpecGate.vizing_domination_above_73_100 =
    (
      let minimum {A : Type} [Fintype A] (F : SimpleGraph A) : ℕ :=
        sInf {n : ℕ | ∃ centres : Finset A, centres.card = n ∧
          ∀ x ∈ (Set.univ : Set A), ∃ a ∈ (centres : Set A), a = x ∨ F.Adj a x}
      ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        let product : SimpleGraph (V × W) := {
          Adj := fun x y => (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
          symm := ⟨fun _ _ h => by
            rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
            · exact Or.inl ⟨h₁.symm,h₂.symm⟩
            · exact Or.inr ⟨h₁.symm,h₂.symm⟩⟩
          loopless := ⟨fun x h => by
            rcases h with ⟨e,_⟩ | ⟨_,e⟩
            · exact G.loopless.irrefl x.1 e
            · exact H.loopless.irrefl x.2 e⟩ }
        (73 / 100 : ℚ) * (minimum G : ℚ) * (minimum H : ℚ) < (minimum product : ℚ)
    ) := rfl

theorem spec_gate_vizing_domination_floor_succ :
    SpecGate.vizing_domination_floor_succ =
    (
      let minimum {A : Type} [Fintype A] (F : SimpleGraph A) : ℕ :=
        sInf {n : ℕ | ∃ centres : Finset A, centres.card = n ∧
          ∀ x ∈ (Set.univ : Set A), ∃ a ∈ (centres : Set A), a = x ∨ F.Adj a x}
      ∀ {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        let product : SimpleGraph (V × W) := {
          Adj := fun x y => (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
          symm := ⟨fun _ _ h => by
            rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
            · exact Or.inl ⟨h₁.symm,h₂.symm⟩
            · exact Or.inr ⟨h₁.symm,h₂.symm⟩⟩
          loopless := ⟨fun x h => by
            rcases h with ⟨e,_⟩ | ⟨_,e⟩
            · exact G.loopless.irrefl x.1 e
            · exact H.loopless.irrefl x.2 e⟩ }
        (73 * minimum G * minimum H) / 100 + 1 ≤ minimum product
    ) := rfl

theorem spec_gate_tutte_berge_formula :
    SpecGate.tutte_berge_formula =
    (
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        ∃ (M : G.Subgraph) (ν : ℕ) (X : Set V), M.IsMatching ∧ M.verts.ncard = 2*ν ∧
          (∀ N : G.Subgraph, N.IsMatching → N.verts.ncard ≤ 2*ν) ∧
          (∀ Y : Set V, ((⊤ : G.Subgraph).deleteVerts Y).coe.oddComponents.ncard ≤
            Y.ncard + (Fintype.card V-2*ν)) ∧
          ((⊤ : G.Subgraph).deleteVerts X).coe.oddComponents.ncard =
            X.ncard + (Fintype.card V-2*ν)
    ) := rfl

theorem spec_gate_common_center_matching :
    SpecGate.common_center_matching =
    (
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (Z : Finset V),
        let nb := fun z : V => Finset.univ.filter fun v => v = z ∨ G.Adj z v
        let graph : SimpleGraph ↥Z := {
          Adj := fun x y => x ≠ y ∧ ∃ z, ({x.val} : Finset V) ∪ {y.val} ⊆ nb z
          symm := ⟨fun _ _ h => by
            obtain ⟨hne,z,hz⟩ := h
            exact ⟨hne.symm,z,by rwa [Finset.union_comm]⟩⟩
          loopless := ⟨fun _ h => h.1 rfl⟩ }
        (∀ z, (Z ∩ nb z).card ≤ 2) →
        ∃ (M : graph.Subgraph) (ν : ℕ), M.IsMatching ∧ M.verts.ncard = 2*ν ∧
          (∀ N : graph.Subgraph, N.IsMatching → N.verts.ncard ≤ 2*ν) ∧
          sInf {n : ℕ | ∃ centres : Finset V, centres.card = n ∧
            ∀ x ∈ (Z : Set V), ∃ a ∈ (centres : Set V), a = x ∨ G.Adj a x} + ν = Z.card
    ) := rfl

theorem spec_gate_bidirectional_coupling :
    SpecGate.bidirectional_coupling =
    (
      ∀ {e f B C d₁ d₂ x y : ℚ}, e+x ≤ C-2/25+f → f+y ≤ B-2/25+e →
        B-d₁ ≤ x → C-d₂ ≤ y → 16/100 ≤ d₁+d₂
    ) := rfl

theorem verified_bundle :
    SpecGate.vizing_domination_above_73_100 ∧ SpecGate.vizing_domination_floor_succ ∧
    SpecGate.tutte_berge_formula ∧ SpecGate.common_center_matching ∧
    SpecGate.bidirectional_coupling ∧ SpecGate.common_center_component_reduction ∧
    SpecGate.weighted_partition_inequality ∧ SpecGate.local_sampling_lower_bound ∧
    SpecGate.certificate_coverage_valid :=
  ⟨Vizing73.vizing_domination_above_73_100,Vizing73.vizing_domination_floor_succ,
    Vizing73.tutte_berge_formula,Vizing73.common_center_matching,Vizing73.bidirectional_coupling,
    Vizing73.structural_results⟩

end Vizing73.Audit

#print axioms Vizing73.vizing_domination_above_73_100
#print axioms Vizing73.vizing_domination_floor_succ
#print axioms Vizing73.Audit.spec_gate_vizing_domination_above_73_100
#print axioms Vizing73.Audit.spec_gate_vizing_domination_floor_succ
#print axioms Vizing73.common_centers
#print axioms Vizing73.clean_incidence
#print axioms Vizing73.partition_range
#print axioms Vizing73.reservation
#print axioms Vizing73.square_range
#print axioms Vizing73.Parts.absence
#print axioms Vizing73.Parts.replacement
#print axioms Vizing73.weighted_partition_inequality
#print axioms Vizing73.improved_packing
#print axioms Vizing73.transferred_upper
#print axioms Vizing73.tutte_berge_formula
#print axioms Vizing73.Audit.spec_gate_tutte_berge_formula
#print axioms Vizing73.Matching.tutte_barrier
#print axioms Vizing73.common_center_component_reduction
#print axioms Vizing73.LocalData.component
#print axioms Vizing73.recover_weights
#print axioms Vizing73.local_sampling_lower_bound
#print axioms Vizing73.sampling_principle
#print axioms Vizing73.bidirectional_coupling
#print axioms Vizing73.Cert.gcdFuel_pos
#print axioms Vizing73.Cert.gcdFuel_dvd
#print axioms Vizing73.Cert.reducePoint_exact
#print axioms Vizing73.Cert.quadOK_sound
#print axioms Vizing73.Cert.balance_sound
#print axioms Vizing73.Cert.edge_sound
#print axioms Vizing73.Cert.all_loads
#print axioms Vizing73.Cert.certificate_ok
#print axioms Vizing73.Cert.certificate_coverage_valid
#print axioms Vizing73.exclude_box
#print axioms Vizing73.floor_succ_iff
#print axioms Vizing73.common_center_matching
#print axioms Vizing73.Audit.spec_gate_common_center_matching
#print axioms Vizing73.Audit.spec_gate_bidirectional_coupling
#print axioms Vizing73.separated_floor
#print axioms Vizing73.sampling_components
#print axioms Vizing73.Cert.replay_sound
#print axioms Vizing73.Cert.polygon_principle
#print axioms Vizing73.Cert.interior_test
#print axioms Vizing73.Cert.expanded_sound
#print axioms Vizing73.domination_of_principles
#print axioms Vizing73.structural_results
#print axioms Vizing73.Audit.verified_bundle
