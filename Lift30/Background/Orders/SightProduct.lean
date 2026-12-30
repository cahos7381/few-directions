module

public import Lift30.Background.Orders.SightSelect

/-!
# The two residual quotients determine a squared direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def choices (S : Finset ℂ) (a b c : ℂ) (U : Finset ℂ) :=
  pair S a b U ∪ pair S a c U

def residue (a b c x : ℂ) := fan a x/(fan b x*fan c x)

theorem pick (hx : x∈S) (ha : fan a x ≠ 0)
    (he : ∃ j : Fin 6, j≠0 ∧ fan a x / row a b c x j ∈ U) :
    x ∈ choices S a b c U ∨ residue a b c x ∈ U := by
  obtain ⟨j,hj,hu⟩ := he
  fin_cases j
  · exact False.elim (hj rfl)
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hu⟩)))
  · exact Or.inl (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hu⟩)))
  · exact Or.inr hu
  · have hh : fan a x / (fan c x * fan a x) ∈ U := hu
    rw [mul_comm,div_mul_eq_div_div,div_self ha,one_div] at hh
    exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,hh⟩)))
  have hh : fan a x / (fan a x * fan b x) ∈ U := hu
  rw [div_mul_eq_div_div,div_self ha,one_div] at hh
  exact Or.inl (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hh⟩)))

theorem multiply (ha : fan a x ≠ 0) (hb : fan b x ≠ 0)
    (hu : residue a b c x ∈ U) (hv : residue b a c x ∈ V) :
    ((fan c x)⁻¹)^2 ∈ U*V := by
  have he : residue a b c x * residue b a c x = ((fan c x)⁻¹)^2 := by
    unfold residue
    simp only [div_eq_mul_inv,mul_inv]
    rw [show fan a x * ((fan b x)⁻¹ * (fan c x)⁻¹) *
        (fan b x * ((fan a x)⁻¹ * (fan c x)⁻¹)) =
        fan a x * (fan a x)⁻¹ * (fan b x * (fan b x)⁻¹) * ((fan c x)⁻¹)^2 by ring,
        mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,one_mul,one_mul]
  exact he ▸ Finset.mul_mem_mul hu hv

theorem choices_size (U : Finset ℂ) (hr : bounded S (rat a b) 18)
    (ht : bounded S (rat a c) 18)
    (hb : Set.InjOn (fan b) ↑S) (hc : Set.InjOn (fan c) ↑S) :
    (choices S a b c U).card ≤ U.card * 38 := by
  have h := Nat.add_le_add (pair_size U hr hb) (pair_size U ht hc)
  exact (card_union_le ..).trans (h.trans (by omega))

end Sight

end Directions
