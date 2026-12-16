module

public import Vizing73.SpecGates
public import Vizing73.Recovery
public import Vizing73.Tails

@[expose] public section

namespace Vizing73

theorem vizing_domination_above_73_100 : SpecGate.vizing_domination_above_73_100 := by
  intro V W _ _ _ _ G H
  exact domination_of_principles sampling_principle Cert.polygon_principle G H

theorem floor_succ_iff (k l n : ℕ) :
    73*k*l/100+1 ≤ n ↔ (73/100 : ℚ)*k*l < n := by
  change 73*k*l/100 < n ↔ _
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 100)]
  have he : (73/100 : ℚ)*k*l = (73*k*l : ℚ)/100 := by ring
  rw [he,div_lt_iff₀ (by norm_num : (0 : ℚ) < 100)]
  norm_cast

theorem vizing_domination_floor_succ : SpecGate.vizing_domination_floor_succ := by
  intro V W _ _ _ _ G H
  exact (floor_succ_iff _ _ _).mpr (vizing_domination_above_73_100 G H)

theorem tutte_berge_formula : SpecGate.tutte_berge_formula := by
  intro V _ G
  exact tutte_berge_extremizers G

theorem common_center_matching : SpecGate.common_center_matching := by
  intro V _ _ G Z hz
  obtain ⟨M,ν,X,hm,hv,hmax,_,hx⟩ := tutte_berge_extremizers (commonGraph G Z)
  rw [Fintype.card_coe] at hx
  exact ⟨M,ν,hm,hv,hmax,(common_center_component_reduction hz hm hv hx).1⟩

theorem bidirectional_coupling : SpecGate.bidirectional_coupling := by
  intro e f B C d₁ d₂ x y h₁ h₂ h₃ h₄
  exact coupling_bound h₁ h₂ h₃ h₄

theorem structural_results :
    SpecGate.common_center_component_reduction ∧ SpecGate.weighted_partition_inequality ∧
    SpecGate.local_sampling_lower_bound ∧ SpecGate.certificate_coverage_valid := by
  refine ⟨?_,?_,?_,Cert.certificate_coverage_valid⟩
  · intro V _ _ G Z hz M ν X hm hv hx
    exact common_center_component_reduction hz hm hv hx
  · intro V W _ _ _ _ G H d P hd hs p h w z M hw hz hz' hm
    exact weighted_partition_inequality hd hs p h hw hz hz' hm
  · intro V _ _ G Y t L w m r s h₀ h₁ hl hw he
    exact local_sampling_lower_bound h₀ h₁ hl hw he

end Vizing73
