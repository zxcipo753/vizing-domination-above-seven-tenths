module

public import Vizing73.Partition

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}

theorem Parts.sum_present {P : Finset V} (p : Parts G P) (d : V → W → Prop) :
    (∑ i ∈ p.centers, size (p.cols d i)) + ∑ h, p.repeats d h =
      mass d univ - mass d (closedNbhdSet G P) := by
  rw [sum_counts,← sum_difference,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  unfold Parts.repeats Parts.present
  ring

theorem Parts.sum_missing {P : Finset V} (p : Parts G P) (H : SimpleGraph W)
    (d : V → W → Prop) :
    (∑ i ∈ p.centers, size (p.absent H d i)) + ∑ h, p.spare H d h =
      mass d univ - mass d P := by
  rw [sum_counts,← sum_difference,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  unfold Parts.spare Parts.missing
  ring

theorem pairing_bound (H : SimpleGraph W) (A : Finset W) :
    2 * gamma H - packingNum H ≤ 2 * size A + size (miss H A) := by
  obtain ⟨R,_,hr,hc⟩ := pairing H (miss H A)
  have h1 := card_le_packingNum hr
  have h2 := miss_need H A
  rw [sub_le_iff_le_add]
  exact_mod_cast (show 2 * domNum H ≤ 2*A.card + (miss H A).card + packingNum H by omega)

theorem block_payment (hd : CoversBoard G H d) (g : V) :
    3 * gamma H - packingNum H ≤ 2 * mass d (closedNbhd G g) + size (row d g) := by
  have h1 := pairing_bound H (row d g)
  have h2 : size (miss H (row d g)) ≤ mass d (openNbhd G g) :=
    le_trans (by exact_mod_cast card_le_card (missed_subset hd g)) (projects_le d _)
  have h3 : gamma H ≤ size (row d g) + size (miss H (row d g)) := by
    exact_mod_cast (miss_need H (row d g)).trans
      (Nat.add_le_add_left (domNumSubset_le_card H _) _)
  rw [mass_closed]
  linarith

theorem mass_packing {P : Finset V} (hp : IsPacking G P) (d : V → W → Prop) :
    mass d (closedNbhdSet G P) = ∑ g ∈ P, mass d (closedNbhd G g) :=
  sum_biUnion (isPacking_iff_disjoint_closedNbhd.mp hp)

theorem partition_range (hd : CoversBoard G H d) {P : Finset V} (hp : IsPacking G P) :
    (2*gamma H-packingNum H)*gamma G + gamma H * size P ≤ 3 * mass d univ := by
  let p := partitionOf G P
  have h0 : 0 ≤ 2*gamma H - packingNum H := by
    have h : (packingNum H : ℚ) ≤ gamma H := by exact_mod_cast packingNum_le_domNum H
    have := Nat.cast_nonneg (α := ℚ) (domNum H)
    linarith
  have h1 := sum_le_sum (s := p.centers) fun i _ => pairing_bound H (p.cols d i)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h1
  change size p.centers * (2*gamma H - packingNum H) ≤
    2 * (∑ i ∈ p.centers, size (p.cols d i)) + ∑ i ∈ p.centers, size (p.absent H d i) at h1
  have h2 := sum_le_sum (s := P) fun g _ => block_payment hd g
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mass_packing hp d] at h2
  change size P * (3 * gamma H - packingNum H) ≤
    2 * mass d (closedNbhdSet G P) + mass d P at h2
  have h3 := mul_nonneg h0 p.delta_range.1
  unfold Parts.delta at h3
  have h4 : 0 ≤ ∑ h, p.repeats d h := sum_nonneg fun h _ => p.repeats_nonneg _ h
  have h5 : 0 ≤ ∑ h, p.spare H d h := sum_nonneg fun h _ => p.spare_nonneg hd h
  linarith only [h1,h2,h3,h4,h5,p.sum_present d,p.sum_missing H d]

-- A reserved point in each selected column comes with a replacement row for every test column.
theorem reserve_block {U : Finset (V × W)}
    (hd : CoversBoard G H (fun g h => (g,h) ∈ U)) (g : V) :
    ∃ R ⊆ U, domNum H ≤ R.card ∧ (∀ z ∈ R, z.1 ∈ closedNbhd G g) ∧
      ∀ h, ∃ a, ∀ z ∈ R, ∀ x, closedAdj (cartesianProduct G H) z (x,h) →
        x ∈ closedNbhd G a := by
  let A := row (fun g h => (g,h) ∈ U) g
  obtain ⟨I,hi,hind,hdom⟩ := independent_cover H (miss H A)
  have h : ∀ y, ∃ x, x ∈ closedNbhd G g ∧ (y ∉ I → x = g) ∧
      (y ∈ A ∪ I → (x,y) ∈ U) := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨x,hx,he⟩ := mem_biUnion.mp (missed_subset hd g (hi hy))
      exact ⟨x,mem_closedNbhd.mpr (Or.inr (mem_openNbhd.mp hx)),fun e => (e hy).elim,
        fun _ => (mem_row (d := fun g h => (g,h) ∈ U)).mp he⟩
    · exact ⟨g,self_mem_closedNbhd g,fun _ => rfl, fun e =>
        (mem_row (d := fun g h => (g,h) ∈ U)).mp ((mem_union.mp e).resolve_right hy)⟩
  choose f hf hf' hm using h
  let F := fun y => (f y,y)
  have hcard : domNum H ≤ (A ∪ I).card := by
    apply domNum_le
    intro y _
    by_cases he : y ∈ closedNbhdSet H A
    · exact mem_closedNbhdSet.mp (block_mono (subset_union_left (s₂ := I)) he)
    obtain ⟨w,hw,e⟩ := hdom y (mem_miss.mpr he)
    exact ⟨w,mem_union_right _ hw,e⟩
  have hinj : Function.Injective F := fun _ _ e => congrArg Prod.snd e
  refine ⟨(A ∪ I).image F,?_,by rwa [card_image_of_injective _ hinj],?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hm y hy
  · intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact hf y
  · intro w
    refine ⟨f w,?_⟩
    intro z hz x e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    change (f y,y) = (x,w) ∨ (G.Adj (f y) x ∧ y = w) ∨ (f y = x ∧ H.Adj y w) at e
    rcases e with e | ⟨e,rfl⟩ | ⟨rfl,e⟩
    · cases e
      exact self_mem_closedNbhd _
    · exact mem_closedNbhd.mpr (Or.inr e)
    · have hw : w ∉ I := by
        intro hw
        rcases mem_union.mp hy with ha | ha
        · exact mem_miss.mp (hi hw) (mem_closedNbhdSet.mpr ⟨y,ha,Or.inr e⟩)
        · exact hind _ ha _ hw e
      rw [hf' w hw]
      exact hf y

theorem reservation (U : Finset (V × W)) (hU : IsDominatingSet (cartesianProduct G H) U)
    {P : Finset V} (hp : IsPacking G P) {i : ℕ} {Z : Finset W} (hz : limited H i Z) :
    domNum G * Z.card + i * (P.card * domNum H) ≤ i * U.card + P.card * Z.card := by
  have hd := board_of_dominating hU
  choose R hs hcard hblock hrep using reserve_block hd
  let B := P.biUnion R
  have hsub : B ⊆ U := biUnion_subset.mpr fun g _ => hs g
  have hdj : (P : Set V).PairwiseDisjoint R := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hz' hz''
    exact disjoint_left.mp ((isPacking_iff_disjoint_closedNbhd.mp hp) hx hy hxy)
      (hblock x z hz') (hblock y z hz'')
  have hb : P.card * domNum H ≤ B.card := by
    rw [show B.card = ∑ g ∈ P, (R g).card from card_biUnion hdj]
    simpa using (sum_le_sum (s := P) fun g _ => hcard g)
  let S := U \ B
  let Q := fun h => S.filter fun z => z.2 ∈ closedNbhd H h
  have hq (h : W) : domNum G ≤ P.card + (Q h).card := by
    choose a ha using fun g => hrep g h
    have hc : domNum G ≤ (P.image a ∪ (Q h).image Prod.fst).card := by
      apply domNum_le
      intro x _
      obtain ⟨z,hz',e⟩ := hU (x,h) trivial
      by_cases hv : z ∈ B
      · obtain ⟨g,hg,hm⟩ := mem_biUnion.mp hv
        exact ⟨a g,mem_union_left _ (mem_image_of_mem _ hg),
          (mem_closedNbhd.mp (ha g z hm x e)).imp Eq.symm id⟩
      have he : z.2 ∈ closedNbhd H h ∧ (z.1 = x ∨ G.Adj z.1 x) := by
        rcases z with ⟨g,w⟩
        change (g,w) = (x,h) ∨ (G.Adj g x ∧ w = h) ∨ (g = x ∧ H.Adj w h) at e
        rcases e with e | ⟨e,rfl⟩ | ⟨rfl,e⟩
        · cases e
          exact ⟨self_mem_closedNbhd _,Or.inl rfl⟩
        · exact ⟨self_mem_closedNbhd _,Or.inr e⟩
        · exact ⟨mem_closedNbhd.mpr (Or.inr e.symm),Or.inl rfl⟩
      have hm : z ∈ Q h := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz',hv⟩,he.1⟩
      exact ⟨z.1,mem_union_right _ (mem_image_of_mem _ hm),he.2⟩
    exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hcount : (∑ h ∈ Z, (Q h).card) ≤ S.card * i := by
    simp only [Q,card_filter]
    rw [sum_comm]
    have ht (z : V × W) : (Z.filter (fun h => z.2 ∈ closedNbhd H h)).card ≤ i := by
      have he : Z.filter (fun h => z.2 ∈ closedNbhd H h) = Z ∩ closedNbhd H z.2 := by
        ext h
        simp only [mem_filter,mem_inter]
        exact and_congr_right fun _ => mem_closedNbhd_symm
      rw [he]
      exact hz z.2
    simpa only [card_filter,sum_const,smul_eq_mul] using sum_le_sum (s := S) fun z _ => ht z
  have hsum := sum_le_sum (s := Z) fun h _ => hq h
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hsum
  have hs' : S.card + B.card = U.card := card_sdiff_add_card_eq_card hsub
  nlinarith only [hsum,hcount,Nat.mul_le_mul_left i hb,congrArg (i * ·) hs']

end

end Vizing73
