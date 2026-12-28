module

public import Directions.NearMinimum.RidgeRowsRealize

/-!
# Constant translates and the symmetry group of the point parameters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

def periods (X : Finset G) (a : G) :=
  (translate a⁻¹ X).filter (fun h => translate h X=X)

theorem period_mem (ha : a' ∈ X') :
    b' ∈ periods X' a' ↔ translate b' X'=X' := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [mem_translate_inv,inv_inv,mul_comm]
  exact h ▸ mem_translate ha

theorem period_group (ha : a' ∈ X') : IsFiniteSubgroup (periods X' a') := by
  refine ⟨(period_mem ha).mpr (translate_one _),?_,?_⟩
  · intro x y hx hy
    rw [period_mem ha,←translate_trans,(period_mem ha).mp hy,(period_mem ha).mp hx]
  intro x hx
  apply (period_mem ha).mpr
  exact (congrArg (translate x⁻¹) ((period_mem ha).mp hx)).symm.trans (by
    rw [translate_trans,inv_mul_cancel,translate_one])

theorem period_includes (ha : a' ∈ A') (hs : A' ⊆ X')
    (h : ∀ x ∈ A', translate x X'=W') : translate a'⁻¹ A' ⊆ periods X' a' := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hb
  rw [period_mem (hs ha),←translate_trans,h x hx,←h _ ha,translate_trans,inv_mul_cancel,
    translate_one]

theorem period_orbit (ha : a' ∈ X') (hx : x' ∈ X') :
    translate x' (periods X' a') ⊆ X' := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_translate_iff.mp hz
  rw [mul_comm]
  exact (period_mem ha |>.mp hu) ▸ mem_translate hx

theorem period_full (ha : a' ∈ X') (hs : X'.card < 2*(periods X' a').card) :
    translate a' (periods X' a')=X' := by
  have hg := period_group ha
  apply Subset.antisymm (period_orbit ha ha)
  intro x hx
  by_contra h
  have hc := (card_le_card (union_subset (period_orbit ha ha) (period_orbit ha hx)))
  have he : translate a' (periods X' a') ≠ translate x (periods X' a') :=
    fun he => h (he.symm ▸ self_mem_translate hg.one_mem)
  rw [card_union_of_disjoint (hg.disjoint_of_ne he),card_translate,card_translate] at hc
  omega

end Board

end CompleteViews

end Directions
