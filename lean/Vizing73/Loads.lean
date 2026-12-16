module

public import Vizing73.CoveringCosts

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open scoped Classical
open Finset

namespace Vizing73

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def row (d : V → W → Prop) (g : V) := univ.filter (d g)

def column (d : V → W → Prop) (h : W) := row (Function.swap d) h

def miss (H : SimpleGraph W) (C : Finset W) := univ \ closedNbhdSet H C

def projects (d : V → W → Prop) (A : Finset V) := A.biUnion (row d)

def CoversBoard (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop) : Prop :=
  ∀ g h, h ∈ closedNbhdSet H (row d g) ∨ g ∈ closedNbhdSet G (column d h)

variable {d : V → W → Prop}

theorem CoversBoard.flip (hd : CoversBoard G H d) : CoversBoard H G (Function.swap d) :=
  fun h g => (hd g h).symm

omit [Fintype V] in
@[simp] theorem mem_row {g : V} {h : W} : h ∈ row d g ↔ d g h := by simp [row]
omit [Fintype W] in
@[simp] theorem mem_column {g : V} {h : W} : g ∈ column d h ↔ d g h := by
  simp [column, Function.swap]

theorem mem_miss {C : Finset W} {h : W} :
    h ∈ miss H C ↔ h ∉ closedNbhdSet H C := by simp [miss]

theorem self_covered {A : Finset V} {g : V} (hg : g ∈ A) :
    g ∈ closedNbhdSet G A := mem_closedNbhdSet.mpr ⟨g,hg,Or.inl rfl⟩

theorem block_mono {A B : Finset V} (hab : A ⊆ B) :
    closedNbhdSet G A ⊆ closedNbhdSet G B := by
  intro g hg
  obtain ⟨x,hx,h⟩ := mem_closedNbhdSet.mp hg
  exact mem_closedNbhdSet.mpr ⟨x,hab hx,h⟩

theorem one_block {A : Finset V} {x : V} (hx : x ∈ A) :
    closedNbhd G x ⊆ closedNbhdSet G A := fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩

theorem miss_need (G : SimpleGraph V) (A : Finset V) :
    domNum G ≤ A.card + need G (miss G A) :=
  domNum_le_card_add_domNumSubset_compl G A

theorem board_of_dominating {U : Finset (V × W)}
    (h : IsDominatingSet (cartesianProduct G H) U) :
    CoversBoard G H (fun g w => (g,w) ∈ U) := by
  intro g w
  obtain ⟨⟨x,y⟩,hm,he⟩ := h (g,w) trivial
  rcases he with he | he
  · cases he
    exact Or.inl (self_covered (mem_row.mpr hm))
  · change (G.Adj x g ∧ y = w) ∨ (x = g ∧ H.Adj y w) at he
    rcases he with ⟨hx,rfl⟩ | ⟨rfl,hy⟩
    · exact Or.inr (mem_closedNbhdSet.mpr ⟨x,mem_column.mpr hm,Or.inr hx⟩)
    · exact Or.inl (mem_closedNbhdSet.mpr ⟨y,mem_row.mpr hm,Or.inr hy⟩)

def mass (d : V → W → Prop) (A : Finset V) : ℚ := ∑ g ∈ A, size (row d g)

theorem mass_swap (d : V → W → Prop) : mass d univ = mass (Function.swap d) univ := by
  simp only [mass,size,row,card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact sum_comm

theorem mass_of_finset (U : Finset (V × W)) :
    mass (fun g w => (g,w) ∈ U) univ = size U := by
  let R := fun g w => (g,w) ∈ U
  have he : ∑ g : V, (row R g).card = U.card := by
    have hf : univ.filter (fun z : V × W => z ∈ U) = U := by ext; simp
    have h := card_filter (fun z : V × W => z ∈ U) univ
    rw [hf,Fintype.sum_prod_type] at h
    simp only [row,R,card_filter]
    exact h.symm
  unfold mass size
  exact_mod_cast he

def occupied (G : SimpleGraph V) (d : V → W → Prop) (g : V) :=
  projects d (closedNbhd G g)

theorem row_subset_occupied (G : SimpleGraph V) (d : V → W → Prop) (g : V) :
    row d g ⊆ occupied G d g :=
  fun _ h => mem_biUnion.mpr ⟨g,self_mem_closedNbhd g,h⟩

theorem missed_subset (hd : CoversBoard G H d) (g : V) :
    miss H (row d g) ⊆ projects d (openNbhd G g) := by
  intro h hh
  have hm := mem_miss.mp hh
  obtain ⟨x,hx,he⟩ := mem_closedNbhdSet.mp ((hd g h).resolve_left hm)
  have hxh := mem_row.mpr (mem_column.mp hx)
  rcases he with rfl | he
  · exact (hm (self_covered hxh)).elim
  · exact mem_biUnion.mpr ⟨x,mem_openNbhd.mpr he.symm,hxh⟩

theorem clean_incidence (hd : CoversBoard G H d) (g : V) :
    ∃ R ⊆ miss H (row d g), IsPacking H R ∧
      2 * domNum H ≤ (row d g).card + (occupied G d g).card + R.card ∧
      ∀ h ∈ R, closedNbhd G g ⊆ closedNbhdSet G (column d h) := by
  let E := occupied G d g \ row d g
  have hs : miss H (row d g) ⊆ E := by
    intro h hh
    obtain ⟨x,hx,hxh⟩ := mem_biUnion.mp (missed_subset hd g hh)
    have hx' := mem_closedNbhd.mpr (Or.inr (mem_openNbhd.mp hx))
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx',hxh⟩,fun e =>
      mem_miss.mp hh (self_covered e)⟩
  obtain ⟨R,hr,hp,hi,hc⟩ := isolated_packing H _ _ hs
  have ha : E.card + (row d g).card = (occupied G d g).card :=
    card_sdiff_add_card_eq_card (row_subset_occupied G d g)
  have hl := miss_need H (row d g)
  refine ⟨R,hr,hp,by omega,?_⟩
  intro h hh x hx
  rcases hd x h with hu | hu
  · obtain ⟨y,hy,he⟩ := mem_closedNbhdSet.mp hu
    rcases he with rfl | he
    · exact self_covered (mem_column.mpr (mem_row.mp hy))
    · have hyo : y ∈ occupied G d g := mem_biUnion.mpr ⟨x,hx,hy⟩
      have hyt : y ∉ row d g := fun hy' => mem_miss.mp (hr hh)
        (mem_closedNbhdSet.mpr ⟨y,hy',Or.inr he⟩)
      exact (hi h hh y (mem_sdiff.mpr ⟨hyo,hyt⟩) he).elim
  · exact hu

omit [Fintype V] in
theorem projects_le (d : V → W → Prop) (A : Finset V) :
    size (projects d A) ≤ mass d A := by
  unfold size projects mass
  exact_mod_cast (card_biUnion_le (s := A) (t := row d))

def load (H : SimpleGraph W) (d : V → W → Prop) (g : V) := size (row d g) / gamma H

def adjacentLoad (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop) (g : V) :=
  ∑ x ∈ openNbhd G g, load H d x

def repeatLoad (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop) (g : V) :=
  (mass d (closedNbhd G g) - size (occupied G d g)) / gamma H

theorem mass_closed (G : SimpleGraph V) (d : V → W → Prop) (g : V) :
    mass d (closedNbhd G g) = size (row d g) + mass d (openNbhd G g) := by
  rw [closedNbhd_eq_insert_openNbhd, mass, sum_insert (not_mem_openNbhd_self g)]
  rfl

omit [Fintype V] in
theorem load_nonneg (H : SimpleGraph W) (d : V → W → Prop) (g : V) : 0 ≤ load H d g :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem adjacent_nonneg (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (g : V) : 0 ≤ adjacentLoad G H d g := sum_nonneg fun x _ => load_nonneg H d x

theorem repeat_nonneg (G : SimpleGraph V) (H : SimpleGraph W) (d : V → W → Prop)
    (g : V) : 0 ≤ repeatLoad G H d g :=
  div_nonneg (sub_nonneg.mpr (projects_le d _)) (Nat.cast_nonneg _)

theorem local_bounds [Nonempty W] (hd : CoversBoard G H d) (g : V) :
    let u := load H d g
    let v := adjacentLoad G H d g
    let e := repeatLoad G H d g
    e ≤ u+v-1 ∧ e ≤ 3*u+v-3+unweighted H := by
  let A := row d g
  let U := miss H A
  let B := occupied G d g
  have h1 : gamma H ≤ size A + (need H U : ℚ) := by exact_mod_cast miss_need H A
  have h2 : (need H U : ℚ) ≤ size U := by exact_mod_cast domNumSubset_le_card H U
  have h3 : size A + size U ≤ size B := by
    have hsub : A ∪ U ⊆ B := by
      intro h hh
      rcases mem_union.mp hh with hm | hm
      · exact row_subset_occupied G d g hm
      obtain ⟨x,hx,hxh⟩ := mem_biUnion.mp (missed_subset hd g hm)
      exact mem_biUnion.mpr ⟨x,mem_closedNbhd.mpr (Or.inr (mem_openNbhd.mp hx)),hxh⟩
    have hdis : Disjoint A U := disjoint_left.mpr fun _ ha hu =>
      mem_miss.mp hu (self_covered ha)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdis] at hcard
    exact_mod_cast hcard
  have h4 : 3*(need H U : ℚ) - size U ≤ unweighted H * gamma H := cost_le H U
  have hg := gamma_pos H
  change (mass d (closedNbhd G g) - size B) / gamma H ≤
    size A / gamma H + adjacentLoad G H d g - 1 ∧
    (mass d (closedNbhd G g) - size B) / gamma H ≤
      3 * (size A / gamma H) + adjacentLoad G H d g - 3 + unweighted H
  have ho : adjacentLoad G H d g = mass d (openNbhd G g) / gamma H := by
    simp only [adjacentLoad,load,mass,sum_div]
  rw [ho,mass_closed]
  change gamma H ≤ size (row d g) + (need H U : ℚ) at h1
  dsimp only [A] at h3 ⊢
  constructor <;> field_simp <;> linarith

end

end Vizing73
