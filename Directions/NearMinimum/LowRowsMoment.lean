module

public import Directions.NearMinimum.LowRowsModel

/-!
# Missing values and their power sums
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

def shiftSet (a : ℂˣ) (X : Finset ℂˣ) := X.image (a * ·)
def seen (X V : Finset ℂˣ) (a : ℂˣ) := shiftSet a X \ shiftSet (a*a) V
def spare (X V W : Finset ℂˣ) (a : ℂˣ) := W \ seen X V a

def powerSum (X : Finset ℂˣ) (j : ℕ) : ℂ := ∑ x∈X, (x:ℂ)^j
def mass (X : Finset ℂˣ) : ℂ := ∏ x∈X, (x:ℂ)

theorem mass_ne (X : Finset ℂˣ) : mass X ≠ 0 := prod_ne_zero_iff.mpr fun x _ => x.ne_zero

@[simp] theorem shift_count (a : ℂˣ) (X : Finset ℂˣ) :
    (shiftSet a X).card=X.card := card_image_of_injective _ (mul_right_injective a)

theorem shift_power (a : ℂˣ) (X : Finset ℂˣ) (j : ℕ) :
    powerSum (shiftSet a X) j = (a:ℂ)^j*powerSum X j := by
  rw [powerSum,shiftSet,sum_image (mul_right_injective a).injOn,powerSum,mul_sum]
  simp only [Units.val_mul,mul_pow]

theorem shift_mass (a : ℂˣ) (X : Finset ℂˣ) :
    mass (shiftSet a X) = (a:ℂ)^X.card*mass X := by
  rw [mass,shiftSet,prod_image (mul_right_injective a).injOn,mass]
  simp only [Units.val_mul,prod_mul_distrib,prod_const]

theorem mem_seen (X V : Finset ℂˣ) (a x : ℂˣ) :
    a*x ∈ seen X V a ↔ x∈X ∧ x/a∉V := by
  have h : a*x ∈ shiftSet (a*a) V ↔ x/a∈V := by
    rw [shiftSet,mem_image]
    constructor
    · rintro ⟨v,hv,he⟩
      rw [show x/a=v from (div_eq_iff_eq_mul).mpr
        ((mul_left_cancel (he.symm.trans (by ac_rfl)) : x=v*a))]
      exact hv
    intro hx
    exact ⟨x/a,hx,by rw [mul_assoc,mul_div_cancel]⟩
  rw [seen,mem_sdiff,h]
  simp [shiftSet]

namespace Charted
variable (h : Charted X A V W)
include h

theorem shift_sub (ha : a∈A) : shiftSet (a*a) V ⊆ shiftSet a X := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨v*a,h.valid _ ha _ hv,by ac_rfl⟩

theorem seen_sub (ha : a∈A) : seen X V a ⊆ W := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hz).1
  obtain ⟨hx,hv⟩ := (mem_seen X V a x).mp hz
  exact (h.read _).mpr ⟨a,ha,x,hx,hv,rfl⟩

theorem spare_count (ha : a∈A) :
    (spare X V W a).card + X.card = W.card+3 := by
  have h₁ := card_sdiff_add_card_eq_card (h.shift_sub ha)
  rw [←seen,shift_count,shift_count,h.three] at h₁
  have h₂ := card_sdiff_add_card_eq_card (h.seen_sub ha)
  rw [←spare] at h₂
  omega

theorem spare_power (ha : a∈A) (j : ℕ) :
    powerSum (spare X V W a) j =
      powerSum W j-(a:ℂ)^j*powerSum X j+((a:ℂ)^j)^2*powerSum V j := by
  have h₁ : powerSum (seen X V a) j + powerSum (shiftSet (a*a) V) j =
      powerSum (shiftSet a X) j := sum_sdiff (h.shift_sub ha)
  have h₂ : powerSum (spare X V W a) j + powerSum (seen X V a) j =
      powerSum W j := sum_sdiff (h.seen_sub ha)
  rw [shift_power,shift_power,Units.val_mul,mul_pow] at h₁
  linear_combination h₂ - h₁

theorem spare_mass (ha : a∈A) :
    mass W*(a:ℂ)^6*mass V=(a:ℂ)^X.card*mass X*mass (spare X V W a) := by
  have h₁ : mass (seen X V a)*mass (shiftSet (a*a) V) =
      mass (shiftSet a X) := prod_sdiff (h.shift_sub ha)
  have h₂ : mass (spare X V W a)*mass (seen X V a) =
      mass W := prod_sdiff (h.seen_sub ha)
  rw [shift_mass,shift_mass,Units.val_mul,h.three] at h₁
  rw [←h₁,←h₂]
  ring

end Charted

end CompleteViews.Floor

end Directions
