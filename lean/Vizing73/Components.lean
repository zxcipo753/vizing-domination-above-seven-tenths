module

public import Vizing73.Loads
public import Vizing73.TutteFormula

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open SimpleGraph Finset
open scoped Classical

namespace Vizing73

noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Z : Finset V}

theorem Separated.vertices {I : Type} {A : Finset I} {C : I → Finset V}
    (h : Separated G A C) : (A : Set I).PairwiseDisjoint C := by
  intro i hi j hj hne
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (h hi hj hne)
    (self_covered hx) (self_covered hy)

-- Separate closed neighborhoods allow a covering center to be charged to at
-- most one component. On a 2-limited target each center covers at most two.
theorem separated_floor {I : Type} {J : Finset I} {C : I → Finset V}
    (hz : limited G 2 Z) (hs : ∀ i ∈ J, C i ⊆ Z) (hd : Separated G J C) :
    (J.biUnion C).card + (∑ i ∈ J, componentValue (C i).card) ≤
      3 * need G (J.biUnion C) := by
  obtain ⟨D,hD,hcover⟩ := exists_min_dominatingSubset G (J.biUnion C)
  let A := fun i => D ∩ closedNbhdSet G (C i)
  have hu : J.biUnion A ⊆ D := biUnion_subset.mpr fun _ _ => inter_subset_left
  have hp : (J : Set I).PairwiseDisjoint A :=
    fun _ hi _ hj hne => Disjoint.mono inter_subset_right inter_subset_right (hd hi hj hne)
  have htotal := card_le_card hu
  rw [card_biUnion hp,hD] at htotal
  have h (i : I) (hi : i ∈ J) : (C i).card + componentValue (C i).card ≤ 3*(A i).card := by
    have hsub : C i ⊆ (A i).biUnion (fun z => C i ∩ closedNbhd G z) := by
      intro x hx
      obtain ⟨z,hz',he⟩ := hcover x (mem_biUnion.mpr ⟨i,hi,hx⟩)
      have hm : x ∈ closedNbhd G z := mem_closedNbhd.mpr (he.imp Eq.symm id)
      have ha : z ∈ A i := mem_inter.mpr ⟨hz',mem_biUnion.mpr ⟨x,hx,mem_closedNbhd_symm.mp hm⟩⟩
      exact mem_biUnion.mpr ⟨z,ha,mem_inter.mpr ⟨hx,hm⟩⟩
    have hc : (C i).card ≤ ∑ _z ∈ A i, (2 : ℕ) := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      exact sum_le_sum fun z _ => (card_le_card (inter_subset_inter_right (hs i hi))).trans (hz z)
    rw [sum_const,smul_eq_mul] at hc
    unfold componentValue
    omega
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← card_biUnion hd.vertices] at hh
  exact hh.trans (Nat.mul_le_mul_left 3 htotal)

def commonGraph (G : SimpleGraph V) (Z : Finset V) : SimpleGraph ↥Z :=
  Matching.link G (fun x : ↥Z => {x.val})

-- Give each unmatched target its own dummy partner. The enlarged perfect
-- matching pays one center per edge, irrespective of where a center lies.
theorem common_cover [Nonempty V] {M : (commonGraph G Z).Subgraph} (hm : M.IsMatching) :
    2 * need G Z ≤ Z.card + M.vertsᶜ.ncard := by
  let W := ↥(M.vertsᶜ : Set ↥Z)
  let f : (↥Z ⊕ W) → Finset V := Sum.elim (fun x : ↥Z => {x.val}) (fun _ => ∅)
  obtain ⟨N,hN⟩ := Matching.pad_perfect hm
  have h : ∀ x y, (Matching.pad (commonGraph G Z) W).Adj x y →
      ∃ z, f x ∪ f y ⊆ closedNbhd G z := by
    rintro (x|x) (y|y) e
    · exact (show (commonGraph G Z).Adj x y from e).2
    · exact ⟨x.val,by simpa [f] using self_mem_closedNbhd (G := G) x.val⟩
    · exact ⟨y.val,by simpa [f] using self_mem_closedNbhd (G := G) y.val⟩
    · exact ⟨Classical.arbitrary V,by simp [f]⟩
  have hall : univ.biUnion f = Z := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,_,hx⟩ := mem_biUnion.mp hv
      cases a with
      | inl x =>
        have e : v = x.val := mem_singleton.mp hx
        exact e.symm ▸ x.property
      | inr y => exact (notMem_empty _ hx).elim
    · intro hv
      exact mem_biUnion.mpr ⟨Sum.inl ⟨v,hv⟩,mem_univ _,mem_singleton_self _⟩
  have hh := Matching.paired_cover (G := G) (f := f) hN h
  have hW : Fintype.card W = M.vertsᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq _
  rw [hall,Fintype.card_sum,Fintype.card_coe,hW] at hh
  exact hh

def componentTargets (G : SimpleGraph V) (Z : Finset V) (X : Set ↥Z)
    (c : (Matching.leftover (commonGraph G Z) X).ConnectedComponent) : Finset V :=
  c.supp.toFinset.image fun x => x.val.val

theorem component_targets_data (G : SimpleGraph V) (Z : Finset V) (X : Set ↥Z) :
    let L := Matching.leftover (commonGraph G Z) X
    let C := componentTargets G Z X
    (∀ c : L.ConnectedComponent, C c ⊆ Z) ∧ Separated G univ C ∧
    (∀ c : L.ConnectedComponent, (C c).card = c.supp.ncard) ∧
    (univ.biUnion C).card + X.ncard = Z.card := by
  let B := (⊤ : (commonGraph G Z).Subgraph).deleteVerts X
  let C := componentTargets G Z X
  have hinj : Function.Injective (fun x : B.verts => x.val.val) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hc (c : B.coe.ConnectedComponent) : (C c).card = c.supp.ncard := by
    unfold C componentTargets
    rw [card_image_of_injective _ hinj,Set.ncard_eq_toFinset_card']
  have hd : Separated G univ C := by
    intro c _ e _ hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp hz
    obtain ⟨v,hv,hzv⟩ := mem_biUnion.mp hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have h1 : B.coe.connectedComponentMk x = c := (Set.mem_toFinset (s := c.supp)).mp hx
    have h2 : B.coe.connectedComponentMk y = e := (Set.mem_toFinset (s := e.supp)).mp hy
    have hxy : x.val ≠ y.val := fun hxy =>
      hne (h1.symm.trans ((congrArg B.coe.connectedComponentMk (Subtype.ext hxy)).trans h2))
    have hadj : (commonGraph G Z).Adj x.val y.val :=
      ⟨hxy,z,union_subset (singleton_subset_iff.mpr (mem_closedNbhd_symm.mp hzu))
        (singleton_subset_iff.mpr (mem_closedNbhd_symm.mp hzv))⟩
    have hb : B.coe.Adj x y := (Subgraph.deleteVerts_adj
      (G' := (⊤ : (commonGraph G Z).Subgraph)) (s := X)).mpr
      ⟨trivial,x.property.2,trivial,y.property.2,hadj⟩
    exact hne (h1.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj hb).trans h2))
  refine ⟨?_,hd,hc,?_⟩
  · intro c x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.val.property
  · have h : (∑ c : B.coe.ConnectedComponent, c.supp.ncard) = Nat.card B.verts :=
      Matching.sum_orders B.coe
    have he : X.ncard + Nat.card B.verts = Z.card := by
      simpa only [Fintype.card_coe] using Matching.residual_count (commonGraph G Z) X
    change (univ.biUnion C).card + X.ncard = Z.card
    rw [card_biUnion hd.vertices]
    simp_rw [hc]
    rw [h,add_comm,he]

-- The deletion and the matching can be any two tight witnesses for the
-- Tutte--Berge identity. A restricted cover gives the reverse inequality.
theorem common_center_component_reduction [Nonempty V] (hz : limited G 2 Z)
    {M : (commonGraph G Z).Subgraph} {ν : ℕ} {X : Set ↥Z}
    (hm : M.IsMatching) (hv : M.verts.ncard = 2*ν)
    (hx : (Matching.leftover (commonGraph G Z) X).oddComponents.ncard =
      X.ncard + (Z.card - 2*ν)) :
    let C := componentTargets G Z X
    let U := univ.biUnion C
    let total := ∑ c, componentValue (C c).card
    need G Z + ν = Z.card ∧ (∀ c, C c ⊆ Z) ∧ Separated G univ C ∧
      3*need G Z + X.ncard = Z.card + total ∧
      3*need G Z ≤ Z.card + total ∧ U.card + total ≤ 3*need G U ∧
      cost G U ≤ unweighted G * gamma G := by
  let B := (⊤ : (commonGraph G Z).Subgraph).deleteVerts X
  let C := componentTargets G Z X
  obtain ⟨hC,hd,hcard,hu⟩ := component_targets_data G Z X
  have hs : ∀ c ∈ univ, C c ⊆ Z := fun c _ => hC c
  have h1 := separated_floor hz hs hd
  have h2 := need_le_of_subset G (biUnion_subset.mpr hs)
  have h3 := common_cover (G := G) (Z := Z) hm
  have h4 := Set.ncard_add_ncard_compl M.verts
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,hv] at h4
  have h5 : 2*(∑ c, componentValue (C c).card) =
      Nat.card B.verts + 3*(Matching.leftover (commonGraph G Z) X).oddComponents.ncard := by
    simp_rw [show ∀ c, (C c).card = c.supp.ncard from hcard]
    exact Matching.sum_values B.coe
  rw [hx] at h5
  have h6 : X.ncard + Nat.card B.verts = Z.card := by
    simpa only [Fintype.card_coe] using Matching.residual_count (commonGraph G Z) X
  change (univ.biUnion C).card + X.ncard = Z.card at hu
  dsimp only [C] at h1 h2 h5 hu ⊢
  refine ⟨?_,hC,hd,?_,?_,h1,cost_le G _⟩ <;> omega

theorem sampling_components [Nonempty V] (G : SimpleGraph V) (Z : Finset V)
    (hz : limited G 2 Z) :
    ∃ (I : Type) (J : Finset I) (C : I → Finset V),
      (∀ i ∈ J, C i ⊆ Z) ∧ Separated G J C ∧
      3 * need G Z ≤ Z.card + ∑ i ∈ J, componentValue (C i).card := by
  obtain ⟨M,ν,X,hm,hv,_,_,hx⟩ := tutte_berge_extremizers (commonGraph G Z)
  rw [Fintype.card_coe] at hx
  obtain ⟨_,hC,hd,_,hs,_⟩ := common_center_component_reduction hz hm hv hx
  exact ⟨_,univ,componentTargets G Z X,fun c _ => hC c,hd,hs⟩

end

end Vizing73
