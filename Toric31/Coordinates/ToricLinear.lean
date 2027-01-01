/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricModel
public import Toric31.Coordinates.ToricField
public import Toric31.GLLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open IntermediateField Label.General
variable {τ ζ x : ℂ}

theorem generated_mem (hx : x∈Shape.generated L) : x∈scalars L := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy|hy
    · exact subset_adjoin _ _ hy
    have h : y⁻¹∈scalars L := subset_adjoin _ _ (Set.mem_inv.mp hy)
    simpa only [inv_inv] using inv_mem h
  | one => exact one_mem _
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

theorem generated_height (hp : p∈T) (hx : x∈Shape.generated (ratios T p)) :
    x∈heightGroup T := by
  have hm : ∀ x∈ratios T p,x∈heightGroup T := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact ratio_mem_heightGroup hp hw
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy|hy
    · exact hm _ hy
    simpa only [inv_inv] using heightGroup_inv (hm _ (Set.mem_inv.mp hy))
  | one => exact one_mem _
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

theorem Coordinates.field_le (h : Coordinates L q f B) : field q ≤ scalars L := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact generated_mem (h.free i)

theorem linear_product {m : ℕ} {u : Fin m → ℂ} {E F : IntermediateField ℚ ℂ}
    (hef : E≤F) (hv : LinearIndependent F v) (hu : LinearIndependent E u)
    (hm : ∀ i,u i∈F) :
    LinearIndependent E (fun i : Fin r × Fin m => u i.2 * v i.1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg ij
  rw [Fintype.sum_prod_type] at hg
  let t : Fin r → F := fun i => ∑ j, inclusion hef (g (i,j)) * (⟨_,hm j⟩ : F)
  have ht : ∑ i,t i • v i=0 := by
    rw [←hg]
    apply sum_congr rfl
    intro i _
    dsimp only [t]
    rw [sum_smul]
    apply sum_congr rfl
    intro j _
    change ((g (i,j):ℂ)*u j)*v i = (g (i,j):ℂ)*(u j*v i)
    rw [mul_assoc]
  have he := Fintype.linearIndependent_iff.mp hv t ht ij.1
  have h₁ : ∑ j,g (ij.1,j) • u j=0 := by
    have hh := congrArg (algebraMap F ℂ) he
    dsimp only [t] at hh
    rw [map_sum,map_zero] at hh
    exact hh
  exact Fintype.linearIndependent_iff.mp hu _ h₁ ij.2


end Toric

end ComplexGap

end Directions.Critical
