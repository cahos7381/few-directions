/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Equality forces every eligible height and both symmetric parameters. -/

variable {ι : Type*} {S : Finset ι} {N i : ℕ} {d t : ℤ}
  {X Y : ι → ℤ}

def extremity (N i : ℕ) : ℤ := positive (i+(count N-1))

theorem Placement.ends (h : Placement N i d) :
    extremity N i ∈ parameters N d ∧ 1-extremity N i ∈ parameters N d := by
  have hp := count_pos N
  have hi : i+(count N-1) ∈ block N d := h.initial.mpr (by omega)
  have he : extremity N i ∈ parameters N d :=
    mem_image.mpr ⟨(_,true),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩
  exact ⟨he,mirror he⟩

theorem Placement.bounds (h : Placement N i d) (ht : t ∈ parameters N d) :
    1-extremity N i ≤ t ∧ t ≤ extremity N i := by
  obtain ⟨⟨j,b⟩,hj,rfl⟩ := mem_image.mp ht
  have hh : i ≤ j ∧ j < i+count N := h.initial.mp (mem_product.mp hj).1
  have hp := positive_ge j
  have he : positive j ≤ extremity N i := positive_mono.monotone (by omega)
  cases b <;> simp only [pair,ite_true,ite_false,Bool.false_eq_true]
    <;> omega

namespace Profile

variable (p : Profile S X Y N)

def param (j : ι) : ℤ := X j + p.shift

theorem inj (hx : Set.InjOn X ↑S) : Set.InjOn p.param ↑S := by
  intro j hj k hk h
  exact hx hj hk (add_right_cancel h)

theorem mem {j : ι} (hj : j ∈ S) : p.param j ∈ parameters N p.offset := by
  obtain ⟨hl,hu⟩ := flip_bounds (p.bounds j hj) p.rev
  exact mem_parameters.mpr ⟨_,hl,hu,p.eqn j hj⟩

theorem subset : S.image p.param ⊆ parameters N p.offset :=
  image_subset_iff.mpr fun _ hj => p.mem hj

theorem card_le (hx : Set.InjOn X ↑S) : S.card ≤ 2*(block N p.offset).card := by
  have hh := card_le_card p.subset
  rwa [card_image_of_injOn (p.inj hx),parameters_card] at hh

include p in
theorem bound (hx : Set.InjOn X ↑S) : S.card ≤ 2*count N :=
  (p.card_le hx).trans (Nat.mul_le_mul_left 2 (height_block_le _ _))

variable (hx : Set.InjOn X ↑S) (he : 2*count N ≤ S.card)
include hx he

theorem full : S.image p.param = parameters N p.offset := by
  apply eq_of_subset_of_card_le p.subset
  rw [card_image_of_injOn (p.inj hx),parameters_card]
  exact (Nat.mul_le_mul_left _ (height_block_le _ _)).trans he

theorem place (hn : 1000 ≤ N) : Placement N (cut (-p.offset)) p.offset := by
  apply placement_of_full hn
  have := p.card_le hx
  exact le_antisymm (height_block_le _ _) (by omega)

theorem opposite {j : ι} (hj : j ∈ S) :
    ∃ k ∈ S, X k+p.shift = 1-(X j+p.shift) := by
  have hh := mirror (p.mem hj)
  rw [← p.full hx he] at hh
  exact mem_image.mp hh

include p in
theorem endpoints {a b : ι} (ha : a ∈ S) (hb : b ∈ S)
    (hmin : ∀ j ∈ S, X a ≤ X j) (hmax : ∀ j ∈ S, X j ≤ X b) :
    Y a = Y b := by
  obtain ⟨j,hj,hj'⟩ := p.opposite hx he ha
  obtain ⟨k,hk,hk'⟩ := p.opposite hx he hb
  have hh := hmin k hk
  have hv := hmax j hj
  have eq : X b+p.shift = 1-(X a+p.shift) := by omega
  have ha' := p.eqn a ha
  have hb' := p.eqn b hb
  rw [eq,show height (1-(X a+p.shift)) = height (X a+p.shift) by unfold height;ring] at hb'
  exact flip_inj N p.rev (by omega)

end Profile

theorem single_axis {T : Points} {Z : ℤ × ℤ → ℤ}
    (hx : Set.InjOn Z ↑T) (he : 2*count N ≤ T.card)
    (h : Profile T Z Prod.fst N) (h' : Profile T Z Prod.snd N) : False := by
  have hn : 1 < T.card := by have := count_pos N;omega
  have hne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hmin⟩ := T.exists_min_image Z hne
  obtain ⟨b,hb,hmax⟩ := T.exists_max_image Z hne
  have hab : a = b := Prod.ext
    (h.endpoints hx he ha hb hmin hmax) (h'.endpoints hx he ha hb hmin hmax)
  apply hn.not_ge
  apply card_le_one.mpr
  intro j hj k hk
  apply hx hj hk
  rw [hab] at hmin
  exact le_antisymm ((hmax j hj).trans (hmin k hk)) ((hmax k hk).trans (hmin j hj))

end Directions.Grid
