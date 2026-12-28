module

public import Directions.Conic.FormEnds

/-!
# The two geometric alternatives are mutually exclusive
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Single.excludes (hs : Single P) (hp : Paired P) (hn : 5≤P.card) : False := by
  obtain ⟨F,g,hu,hd,ha⟩ := hs
  obtain ⟨L,w,hw,hv,hb⟩ := hp
  let G := L.symm.trans F
  have hh : ∀ x∈P.image L, G x∈arc g P.card := by
    rw [←ha]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have he : G (L y)=F y := by simp [G]
    rw [he];exact mem_image_of_mem _ hy
  have ht : UnitSet (P.image L) := by rw [hb];exact paired_unit hw
  have h₀ := fixed_centre G (by rw [card_image_of_injective _ L.injective];exact hn :
    5≤(P.image L).card) ht (fun _ hx => single_unit hu _ (hh _ hx))
  have hs (j : ℕ) (hj : j<P.card/2) : G (w^j)=1 ∨ G (w^j)=-1 := by
    apply single_sign hd (unit_ne hu)
    · exact hh _ (by rw [hb];exact mem_twinSet.mpr (.inl ⟨j,by omega,rfl⟩))
    rw [←map_sign h₀]
    exact hh _ (by rw [hb];exact mem_twinSet.mpr (.inr ⟨j,hj,neg_one_mul _⟩))
  have h₁ := hs 0 (by omega)
  have h₂ := hs 1 (by omega)
  rw [pow_zero] at h₁
  rw [pow_one] at h₂
  apply hv 1 (by omega) (by omega)
  rcases no_mix h₀ h₁ h₂ with h|h <;> simp [h]

end Turn.Shapes

end Directions
