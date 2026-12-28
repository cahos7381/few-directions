module

public import Directions.Conic.PetalFront

/-!
# One starting layer gives a single complete run, with no cyclic remainder
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


def block (H : Finset ℂˣ) (x d : ℂˣ) (k : ℕ) :=
  ((range k).image (fun i => d^i*x))*H

theorem mem_block : y∈block H x d k ↔ ∃ i<k, y∈translate (d^i*x) H := by
  constructor
  · intro hy
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_mul.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨i,mem_range.mp hi,mem_translate hw⟩
  rintro ⟨i,hi,hy⟩
  exact translate_subset_mul (mem_image_of_mem _ (mem_range.mpr hi)) hy

theorem first_gap (hx : x∈starts X d) :
    ∃ k, 0<k ∧ d^k*x∉X ∧ ∀ j<k, d^j*x∈X := by
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  have hu : ∃ k : ℕ, d^k*x∉X := by
    by_contra! hh
    let C := X.filter fun y => ∃ i : ℕ, d^i*x=y
    have hc : translate d C=C := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_translate ..).ge
      intro y hy
      obtain ⟨-,i,rfl⟩ := mem_filter.mp hy
      rw [←mul_assoc,←pow_succ']
      exact mem_filter.mpr ⟨hh _,_,rfl⟩
    have he : x∈translate d C := hc.symm.subset (mem_filter.mpr ⟨hx,0,by simp⟩)
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp he
    rw [mul_div_cancel_left] at hn
    exact hn (mem_filter.mp hy).1
  refine ⟨Nat.find hu,?_,Nat.find_spec hu,fun j hj => not_not.mp (Nat.find_min hu hj)⟩
  have ht := Nat.find_spec hu
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,pow_zero,one_mul] at ht
  exact ht hx

namespace Completion
variable (o : Completion A H X)
include o

theorem span (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card)
    (hx : x∈starts X d) (hl : (starts X d).card<2*H.card)
    (hk : 0<k) (he : d^k*x∉X) (hr : ∀ j<k, d^j*x∈X) : X=block H x d k := by
  refine Subset.antisymm ?_ ?_
  · by_contra hn
    obtain ⟨y,hy,ht⟩ := not_subset.mp hn
    refine o.no_cycle hc hb (sdiff_subset (t:=block H x d k)) ?_ ⟨y,mem_sdiff.mpr ⟨hy,ht⟩⟩
    intro z hz
    obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
    have h₁ : z/d∈X := by
      by_contra hh
      have h₂ : z∈starts X d := mem_filter.mpr ⟨hz,hh⟩
      rw [o.unique hx hl] at h₂
      exact hu (mem_block.mpr ⟨0,hk,by simpa⟩)
    refine mem_sdiff.mpr ⟨h₁,fun h₂ => ?_⟩
    obtain ⟨i,hi,hw⟩ := mem_block.mp h₂
    have h₃ : z∈translate (d^(i+1)*x) H := by
      rw [pow_succ',mul_assoc,←translate_trans]
      simpa using (mem_translate (x:=d) hw)
    by_cases h₄ : i+1<k
    · exact hu (mem_block.mpr ⟨_,h₄,h₃⟩)
    rw [show i+1=k by omega] at h₃
    apply he
    apply o.orbit hz
    rw [o.group.coset_eq h₃]
    exact self_mem_translate o.group.one_mem
  intro y hy
  obtain ⟨j,hj,ht⟩ := mem_block.mp hy
  exact o.orbit (hr j hj) ht

end Completion

end Turn.Petals

end Directions
