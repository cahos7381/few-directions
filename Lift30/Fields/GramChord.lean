/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearCompare
/-!
# Recovering normalized chord lengths from direction cross ratios
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


/-- Squared chord length on the unit circle. -/
def chord (x y : ℂ) := 2-2*(x/y).re

theorem cast_chord (hx : ‖x‖=1) (hy : ‖y‖=1) :
    (chord x y:ℂ)=-(x-y)^2/(x*y) := by
  have hn : ‖x/y‖=1 := by rw [norm_div,hx,hy,div_one]
  have ha := unit_ne hx
  have hb := unit_ne hy
  have hc := Complex.add_conj (x/y)
  rw [←Complex.inv_eq_conj hn] at hc
  unfold chord
  push_cast at hc ⊢
  rw [←hc]
  field_simp
  ring

theorem chord_ne (hx : ‖x‖=1) (hy : ‖y‖=1) (hne : x≠y) : chord x y≠0 := by
  have e : (chord x y:ℂ)≠0 := by
    rw [cast_chord hx hy]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hne)))
      (mul_ne_zero (unit_ne hx) (unit_ne hy))
  exact_mod_cast e

theorem circumcircle (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    (chord x y+chord y z+chord x z)^2 - 2*(chord x y^2+chord y z^2+chord x z^2)
      = chord x y*chord y z*chord x z := by
  have ha := unit_ne hx
  have hb := unit_ne hy
  have hc := unit_ne hz
  apply Complex.ofReal_injective
  push_cast
  rw [cast_chord hx hy,cast_chord hy hz,cast_chord hx hz]
  field_simp
  ring

theorem product_code (hu : UnitSet P) (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    -(x*y)∈codes P := by
  have hh := (Turn.Shapes.mem_products hu).mpr ⟨x,hx,y,hy,hne,rfl⟩
  obtain ⟨u,hu',he⟩ := mem_image.mp hh
  rw [←he,neg_neg]
  exact hu'

/-- Compare two chords using the four cross edges. The two chords
are disjoint as vertex sets. Parallel cross edges are allowed. -/
theorem disjoint_chords (hu : UnitSet P) (hp : Over K P)
    (hx : x∈P) (hy : y∈P) (ha : a∈P) (hb : b∈P)
    (hxa : x≠a) (hxb : x≠b) (hya : y≠a) (hyb : y≠b) (hab : a≠b) :
    ∃ t∈K, chord x y=t*chord a b := by
  have hn := unit_ne (hu _ hy)
  have hm := unit_ne (hu _ hb)
  have hv : ‖x/y‖=1 := by rw [norm_div,hu _ hx,hu _ hy,div_one]
  have hw : ‖a/b‖=1 := by rw [norm_div,hu _ ha,hu _ hb,div_one]
  let F := AffineEquiv.refl ℝ ℂ
  have hf : P.image F=P := by simp [F]
  have h₁ : -(y*b)∈codes (P.image F) := by rw [hf];exact product_code hu hy hb hyb
  have h₂ : a/b*(-(y*b))∈codes (P.image F) := by
    rw [hf,mul_neg,mul_comm y b,←mul_assoc,div_mul_cancel₀ _ hm,mul_comm]
    exact product_code hu hy ha hya
  have h₃ : x/y*(-(y*b))∈codes (P.image F) := by
    rw [hf,mul_neg,←mul_assoc,div_mul_cancel₀ _ hn]
    exact product_code hu hx hb hxb
  have h₄ : a/b*(x/y*(-(y*b)))∈codes (P.image F) := by
    rw [hf,mul_neg,←mul_assoc,div_mul_cancel₀ _ hn,mul_neg,mul_comm x b,
      ←mul_assoc,div_mul_cancel₀ _ hm,mul_comm]
    exact product_code hu hx ha hxa
  obtain ⟨t,ht,he⟩ := hp.cross F h₁ h₂ h₃ h₄
  have h := ratio_square (unit_ne (codes_unit h₁)) (unit_ne hw)
    (mt (div_eq_one_iff_eq hm).mp hab) (unit_ne hv)
  rw [←he,Complex.inv_eq_conj hw,Complex.add_conj,
    Complex.inv_eq_conj hv,Complex.add_conj] at h
  have hi : t * (2*(a/b).re-2) + 2 = 2*(x/y).re := by exact_mod_cast h
  exact ⟨t,ht,by unfold chord;linarith⟩

end Directions.BandGap.Lift.Drop.Gram
