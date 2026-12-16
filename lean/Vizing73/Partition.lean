module

public import Vizing73.Loads

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : V → W → Prop}

structure Parts (G : SimpleGraph V) (P : Finset V) where
  centers : Finset V
  assign : V → V
  minimal : centers.card = need G (miss G P)
  covers : ∀ g ∈ miss G P, assign g ∈ centers ∧ g ∈ closedNbhd G (assign g)

theorem exists_parts (G : SimpleGraph V) (P : Finset V) : Nonempty (Parts G P) := by
  obtain ⟨C,hc,hd⟩ := exists_min_dominatingSubset G (miss G P)
  have h : ∀ g, ∃ i, g ∈ miss G P → i ∈ C ∧ g ∈ closedNbhd G i := by
    intro g
    by_cases hg : g ∈ miss G P
    · obtain ⟨i,hi,he⟩ := hd g hg
      exact ⟨i,fun _ => ⟨hi,mem_closedNbhd.mpr (he.imp Eq.symm id)⟩⟩
    · exact ⟨g,fun e => (hg e).elim⟩
  choose f hf using h
  exact ⟨⟨C,f,hc,hf⟩⟩

def partitionOf (G : SimpleGraph V) (P : Finset V) := Classical.choice (exists_parts G P)

theorem sum_sizes {α β : Type} [Fintype β] (A : Finset α) (f : α → Finset β) (w : β → ℚ) :
    (∑ i ∈ A, ∑ j ∈ f i, w j) =
      ∑ j, w j * size (A.filter fun i => j ∈ f i) := by
  calc
    _ = ∑ i ∈ A, ∑ j : β, if j ∈ f i then w j else 0 := by
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem sum_counts {α β : Type} [Fintype β] (A : Finset α) (f : α → Finset β) :
    (∑ i ∈ A, size (f i)) =
      ∑ j, size (A.filter fun i => j ∈ f i) := by
  simpa [size] using sum_sizes A f (fun _ => 1)

theorem mass_by_col (d : V → W → Prop) (A : Finset V) :
    mass d A = ∑ h, size (column d h ∩ A) := by
  unfold mass
  rw [sum_counts]
  apply sum_congr rfl
  intro h _
  apply congrArg size
  ext g
  simp [and_comm]

theorem size_add_diff {α : Type} (A B : Finset α) :
    size (A \ B) + size (A ∩ B) = size A := by
  have h := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := A) (s₂ := B))
  have he : A \ (A ∩ B) = A \ B := by ext; simp
  rw [he] at h
  exact_mod_cast h

theorem sum_difference (d : V → W → Prop) (A : Finset V) :
    (∑ h, size (column d h \ A)) = mass d univ - mass d A := by
  rw [eq_sub_iff_add_eq,mass_by_col d A,← sum_add_distrib]
  simp_rw [size_add_diff]
  exact (mass_swap d).symm

namespace Parts

variable {P : Finset V} (p : Parts G P)

def cols (d : V → W → Prop) (i : V) : Finset W :=
  univ.filter fun h => ∃ g ∈ miss G P, p.assign g = i ∧ d g h

def absent (H : SimpleGraph W) (d : V → W → Prop) (i : V) : Finset W :=
  miss H (p.cols d i)

def missing (H : SimpleGraph W) (d : V → W → Prop) (h : W) :=
  p.centers.filter fun i => h ∈ p.absent H d i

def present (d : V → W → Prop) (h : W) :=
  p.centers.filter fun i => h ∈ p.cols d i

def charged (H : SimpleGraph W) (d : V → W → Prop) (h : W) :=
  p.centers.filter fun i => h ∈ closedNbhdSet H (p.absent H d i)

def delta := size P + size p.centers - gamma G

def spare (H : SimpleGraph W) (d : V → W → Prop) (h : W) :=
  size (column d h \ P) - size (p.missing H d h)

def repeats (d : V → W → Prop) (h : W) :=
  size (column d h \ closedNbhdSet G P) - size (p.present d h)

theorem delta_range : 0 ≤ p.delta ∧ p.delta ≤ size P := by
  have hs : need G (miss G P) ≤ domNum G := domNumSubset_mono (G := G) (Set.subset_univ _)
  have ht := miss_need G P
  have h1 : (need G (miss G P) : ℚ) ≤ gamma G := by exact_mod_cast hs
  have h2 : gamma G ≤ size P + (need G (miss G P) : ℚ) := by exact_mod_cast ht
  unfold delta size
  rw [p.minimal]
  constructor <;> linarith

theorem replace_parts (hd : CoversBoard G H d) (h : W) :
    IsDominating G (↑((column d h \ P) ∪ (p.centers \ p.missing H d h)))
      (miss G P) := by
  intro g hg
  obtain ⟨hi,hgi⟩ := p.covers g hg
  by_cases hm : p.assign g ∈ p.missing H d h
  · have hmiss := mem_miss.mp (mem_filter.mp hm).2
    have hn : h ∉ closedNbhdSet H (row d g) := by
      refine mt (fun hh => block_mono (G := H) (A := row d g) (B := p.cols d (p.assign g)) ?_ hh) hmiss
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,g,hg,rfl,mem_row.mp hy⟩
    obtain ⟨x,hx,he⟩ := mem_closedNbhdSet.mp ((hd g h).resolve_left hn)
    have hx' : x ∉ P := fun e => mem_miss.mp hg (mem_closedNbhdSet.mpr ⟨x,e,he⟩)
    exact ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩),he⟩
  · exact ⟨_,mem_union_right _ (mem_sdiff.mpr ⟨hi,hm⟩),
      (mem_closedNbhd.mp hgi).imp Eq.symm id⟩

theorem missing_le (hd : CoversBoard G H d) (h : W) :
    (p.missing H d h).card ≤ (column d h \ P).card := by
  have h1 := domNumSubset_le (p.replace_parts hd h)
  have h2 := card_union_le (column d h \ P) (p.centers \ p.missing H d h)
  have h3 := card_sdiff_add_card_eq_card
    (show p.missing H d h ⊆ p.centers from filter_subset _ _)
  have h4 := p.minimal
  unfold need at h4
  omega

theorem spare_nonneg (hd : CoversBoard G H d) (h : W) : 0 ≤ p.spare H d h :=
  sub_nonneg.mpr (by exact_mod_cast p.missing_le hd h)

theorem present_le (d : V → W → Prop) (h : W) :
    (p.present d h).card ≤ (column d h \ closedNbhdSet G P).card := by
  apply le_trans _ (card_image_le (s := column d h \ closedNbhdSet G P) (f := p.assign))
  apply card_le_card
  intro i hi
  obtain ⟨g,hg,e,hgh⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
  exact mem_image.mpr ⟨g,mem_sdiff.mpr ⟨mem_column.mpr hgh,mem_miss.mp hg⟩,e⟩

theorem repeats_nonneg (d : V → W → Prop) (h : W) : 0 ≤ p.repeats d h :=
  sub_nonneg.mpr (by exact_mod_cast p.present_le d h)

theorem absence (H : SimpleGraph W) (d : V → W → Prop) (h : W) :
    size (p.charged H d h) ≤ gamma G - size (column d h) + p.delta +
      p.repeats d h + max 0 (size (column d h ∩ closedNbhdSet G P) - size P) := by
  have hs : p.charged H d h ∪ p.present d h ⊆ p.centers :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hd : Disjoint (p.charged H d h) (p.present d h) := by
    apply disjoint_left.mpr
    intro i hi hc
    obtain ⟨y,hy,he⟩ := mem_closedNbhdSet.mp (mem_filter.mp hi).2
    exact mem_miss.mp hy (mem_closedNbhdSet.mpr
      ⟨h,(mem_filter.mp hc).2,he.imp Eq.symm (fun e => e.symm)⟩)
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd] at hu
  have hq : size (p.charged H d h) + size (p.present d h) ≤ size p.centers := by
    exact_mod_cast hu
  unfold delta repeats
  linarith [size_add_diff (column d h) (closedNbhdSet G P),
    le_max_right (0 : ℚ) (size (column d h ∩ closedNbhdSet G P) - size P)]

theorem replacement (hd : CoversBoard G H d) (h : W) (C : Finset V)
    (hs : C ⊆ P \ column d h)
    (hc : ∀ g ∈ C, closedNbhd G g ⊆ closedNbhdSet G (column d h)) :
    size C ≤ p.delta + p.spare H d h := by
  let A := column d h
  let B := p.centers \ p.missing H d h
  let R := (P \ A) \ C
  have hdom : IsDominatingSet G (↑((A ∪ B) ∪ R)) := by
    intro x _
    by_cases hx : x ∈ closedNbhdSet G P
    · obtain ⟨g,hg,he⟩ := mem_closedNbhdSet.mp hx
      by_cases ha : g ∈ A
      · exact ⟨g,mem_union_left _ (mem_union_left _ ha),he⟩
      by_cases hg' : g ∈ C
      · obtain ⟨z,hz,he'⟩ := mem_closedNbhdSet.mp
          (hc g hg' (mem_closedNbhd.mpr (he.imp Eq.symm id)))
        exact ⟨z,mem_union_left _ (mem_union_left _ hz),he'⟩
      · exact ⟨g,mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hg,ha⟩,hg'⟩),he⟩
    · obtain ⟨g,hg,he⟩ := p.replace_parts hd h x (mem_miss.mpr hx)
      have hb : g ∈ A ∪ B := (union_subset_union sdiff_subset (Subset.refl _)) hg
      exact ⟨g,mem_union_left _ hb,he⟩
  have h1 := (domNum_le hdom).trans (card_union_le _ _)
  have h2 := card_union_le A B
  have h3 : R.card + C.card = (P \ A).card := card_sdiff_add_card_eq_card hs
  have h4 : B.card + (p.missing H d h).card = p.centers.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h5 : A.card + (P \ A).card = P.card + (A \ P).card := by
    have e := card_sdiff_add_card (s := A) (t := P)
    have f := card_sdiff_add_card (s := P) (t := A)
    rw [union_comm] at e
    omega
  have h6 : C.card + domNum G + (p.missing H d h).card ≤
      P.card + p.centers.card + (A \ P).card := by omega
  have h7 : size C + gamma G + size (p.missing H d h) ≤
      size P + size p.centers + size (column d h \ P) := by exact_mod_cast h6
  unfold delta spare
  linarith

end Parts

end

end Vizing73
