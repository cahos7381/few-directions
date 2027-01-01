/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibrePlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! Horizontal fibres and one exposed end per occupied coset. -/

open Fibres

def horizontal : AddSubgroup ℂ := AddSubgroup.zmultiples 1

def joint (A : Finset ℂ) (q : ℂ) :=
  ends A 1 ∪ (A.image (q*·) \ A)

structure Reps (A R : Finset ℂ) : Prop where
  ends_sub : R ⊆ ends A 1
  covers : ∀ x∈A, ∃ y∈R, x-y∈horizontal
  unique : ∀ {x y : ℂ}, x∈R → y∈R → x-y∈horizontal → x=y

variable {A B R S : Finset ℂ} {x y q : ℂ} {M e : ℕ}

theorem representatives (A : Finset ℂ) : ∃ R, Reps A R := by
  let V := A.image (cell A horizontal)
  have hh : ∀ U∈V, ∃ r∈ends A 1, cell A horizontal r=U := by
    intro U hU
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hU
    obtain ⟨r,hr,he⟩ := endpoint hx (AddSubgroup.mem_zmultiples (1:ℂ)) one_ne_zero
    exact ⟨r,hr,same_cell A he⟩
  choose! f he hf using hh
  refine ⟨V.image f,image_subset_iff.mpr he,?_,?_⟩
  · intro x hx
    have hu : cell A horizontal x∈V := mem_image_of_mem _ hx
    refine ⟨_,mem_image_of_mem f hu,?_⟩
    have hv : x∈cell A horizontal (f (cell A horizontal x)) := by
      rw [hf _ hu]
      exact cell_self _ hx
    exact (member.mp hv).2
  intro x y hx hy hxy
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hx
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hy
  exact congrArg f ((hf _ hU).symm.trans ((same_cell A hxy).trans (hf _ hW)))

theorem Reps.end_free (h : Reps A R) (hx : x∈R) : x ∉ A :=
  (mem_sdiff.mp (h.ends_sub hx)).2

theorem Reps.member_cell (h : Reps A R) (hx : x∈R) :
    (cell A horizontal x).Nonempty := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_sdiff.mp (h.ends_sub hx)).1
  exact ⟨y,member.mpr ⟨hy,by
    have he : (1:ℂ)∈horizontal := AddSubgroup.mem_zmultiples _
    simpa using horizontal.neg_mem he⟩⟩

theorem Reps.disjoint (h : Reps A R) (hS : S ⊆ R) :
    (S:Set ℂ).PairwiseDisjoint (cell A horizontal) := by
  intro x hx y hy hn
  apply disjoint_left.mpr
  intro z h₁ h₂
  apply hn
  apply h.unique (hS hx) (hS hy)
  simpa using horizontal.sub_mem (member.mp h₂).2 (member.mp h₁).2

def long (A R : Finset ℂ) (M : ℕ) :=
  R.filter fun x => M ≤ (cell A horizontal x).card

theorem long_sub (A R : Finset ℂ) (M : ℕ) : long A R M ⊆ R := filter_subset _ _

theorem Reps.long_sub_joint (h : Reps A R) :
    long A R M ⊆ joint A q :=
  (long_sub ..).trans (h.ends_sub.trans subset_union_left)

theorem Reps.capacity (h : Reps A R) (hs : S ⊆ long A R M)
    (hb : ∀ x∈S, cell A horizontal x ⊆ B) : M*S.card ≤ B.card := by
  have hu : S.biUnion (cell A horizontal) ⊆ B := biUnion_subset.mpr hb
  have hv := card_le_card hu
  rw [card_biUnion (h.disjoint (hs.trans (long_sub ..)))] at hv
  rw [Nat.mul_comm]
  exact (show S.card*M ≤ ∑ x∈S, (cell A horizontal x).card from calc
    _ = ∑ _x∈S, M := by simp
    _ ≤ _ := sum_le_sum fun x hx => (mem_filter.mp (hs hx)).2).trans hv

theorem Reps.volume (h : Reps A R) (M : ℕ) : M*(long A R M).card ≤ A.card :=
  h.capacity (Subset.refl _) (fun _ _ => cell_subset ..)

theorem Reps.long_bound (h : Reps A R) (he : (joint A q).card ≤ e) (M : ℕ) :
    (long A R M).card ≤ e := (card_le_card h.long_sub_joint).trans he

theorem joint_pos (ha : A.Nonempty) (q : ℂ) : 0 < (joint A q).card := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨r,hr,_⟩ := endpoint hx (AddSubgroup.mem_zmultiples (1:ℂ)) one_ne_zero
  exact card_pos.mpr ⟨r,mem_union_left _ hr⟩

end Directions.Critical.ComplexGap.Tail
