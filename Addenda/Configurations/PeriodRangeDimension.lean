module

public import Addenda.Configurations.PeriodRangeModel

/-!
# Equivalence of the symmetric space with the anchored equality kernel
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

theorem reindex_dim (f : ι → ℝ) (e : ι ≃ κ) (he : e a=b) :
    dim a f=dim b (f ∘ e.symm) := by
  let L : space a f ≃ₗ[ℝ] space b (f ∘ e.symm) := {
    toFun := fun g => ⟨g.val ∘ e.symm,
      obeys.reindex g.property e.symm (e.symm_apply_eq.mpr he.symm)⟩
    invFun := fun g => ⟨g.val ∘ e,by
      change obeys a f (g.val ∘ e) 0
      simpa [Function.comp_assoc] using (obeys.reindex (show obeys b (f ∘ e.symm) g.val 0 from g.property) e he)⟩
    left_inv := fun g => by apply Subtype.ext;ext; simp
    right_inv := fun g => by apply Subtype.ext;ext; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact L.finrank_eq

variable {x y : Fin (n+1) → ℝ}

theorem tail_kernel (hy : y 0=0) :
    y∈space 0 x ↔ y ∘ Fin.succ∈directions (normals x) := by
  constructor
  · intro h p hp
    obtain ⟨i,j,k,l,t,ht,he,rfl⟩ := (mem_filter.mp hp).2
    rw [coeff_real hy]
    linarith [h.2 i j k l t ht he]
  intro h
  refine ⟨hy,fun i j k l t ht he => ?_⟩
  have hw := h _ (coeff_mem ht he)
  rw [coeff_real hy] at hw
  linarith

theorem dim_eq (x : Fin (n+1) → ℝ) : dim 0 x=degrees x := by
  let L : space 0 x →ₗ[ℝ] directions (normals x) := {
    toFun := fun g => ⟨g.val ∘ Fin.succ,(tail_kernel g.property.1).mp g.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hh : Function.Bijective L := by
    constructor
    · intro g h he
      apply Subtype.ext
      ext i
      cases i using Fin.cases with
      | zero => exact g.property.1.trans h.property.1.symm
      | succ i => exact congrFun (congrArg Subtype.val he) i
    intro z
    have he : (Fin.cons (0:ℝ) z.val : Fin (n+1) → ℝ) ∘ Fin.succ=z.val := by ext;simp
    have hz : (Fin.cons (0:ℝ) z.val : Fin (n+1) → ℝ) 0=0 := Fin.cons_zero ..
    refine ⟨⟨_,(tail_kernel hz).mpr (by rw [he];exact z.property)⟩,?_⟩
    exact Subtype.ext he
  exact (LinearEquiv.ofBijective L hh).finrank_eq

end PeriodRange

end Directions
