module

public import Directions.Conic.SpinBoundary

/-!
# An adjacent pair of nearly full directions forces a finite subgroup
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

def label (F : PlaneMap) (a : ℝ) : ℂˣ :=
  Units.mk0 (-(phase F a)) (neg_ne_zero.mpr (unit_ne (code_norm (vec_ne F a))))

theorem label_val (F : PlaneMap) (a : ℝ) : (label F a : ℂ) = -phase F a := rfl

theorem label_div (F : PlaneMap) (a c : ℝ) :
    ((label F c / label F a : ℂˣ) : ℂ)=phase F c / phase F a := by
  rw [Units.val_div_eq_div_val,label_val,label_val,neg_div_neg_eq]

theorem rises (hP : Regular P) (hs : coords A ⊆ P.image F)
    (hu : ∀ x∈coords A, ‖x‖=1)
    (ha : At P i a) (hb : At P (i+1) b)
    (hne : v≠1) (hne' : v≠label F b/label F a)
    (hm : label F a*v∈restricted A) :
    value (vec F a) (vec F b) v <
      value (vec F a) (vec F b) (↑(v/(label F b/label F a)) : ℂ) := by
  have hh : (-(↑(label F a*v) : ℂ))∈codes (coords A) := by
    rw [codes_units hu]
    exact mem_image_of_mem _ (mem_coords.mpr hm)
  obtain ⟨j,c,hc,hr⟩ := represented hP (codes_mono hs hh)
  have he : label F c=label F a*v := Units.ext (by rw [label_val,hr,neg_neg])
  have h₁ : c≠a := by
    intro e
    rw [e] at he
    exact hne (mul_left_cancel (he.symm.trans (mul_one _).symm))
  have hw : v=label F c/label F a := by rw [he,mul_comm,mul_div_cancel_right]
  have h₂ : c≠b := fun e => hne' (by rwa [e] at hw)
  have hr' := increase F (ha.less hb (by omega)) (ha.outer hb hc h₁ h₂)
  rw [hw,div_div_div_cancel_right,label_div,label_div]
  exact hr'

theorem value_inv (x y : ℂ) (hv : ‖(v : ℂ)‖=1) :
    value x y (↑(v⁻¹) : ℂ) = -value x y v := by
  have hi : (↑(v⁻¹) : ℂ)=conj (v : ℂ) := by
    apply mul_left_cancel₀ v.ne_zero
    rw [unit_conj hv]
    exact Units.mul_inv v
  rw [hi]
  simp [value,chart]
  ring

theorem div_norm (hu : ∀ x∈coords A, ‖x‖=1) (hv : v∈A/A) :
    ‖(v : ℂ)‖=1 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  rw [Units.val_div_eq_div_val,norm_div,hu _ (mem_coords.mpr hx),hu _ (mem_coords.mpr hy),
    div_one]

theorem label_inj (F : PlaneMap) : Function.Injective (label F) := by
  intro a b h
  have e := congrArg Units.val h
  rw [label_val,label_val,neg_inj] at e
  exact injective F e

theorem drift (hP : Regular P) (hs : coords A ⊆ P.image F)
    (hu : ∀ x∈coords A, ‖x‖=1)
    (ha : At P i a) (hb : At P (i+1) b)
    (hd : DensePair A (label F a) (label F b)) :
    Drift A (label F a) (label F b) := by
  refine ⟨fun w => value (vec F a) (vec F b) w,?_⟩
  intro v hv hne hne'
  have hst : label F a≠label F b := fun h => (ha.less hb (by omega)).ne (label_inj F h)
  rcases hd.side hst hv with hm|hm
  · exact rises hP hs hu ha hb hne hne' hm
  let d := label F b/label F a
  have h₁ : d/v≠1 := fun he => hne' (div_eq_one.mp he).symm
  have h₂ : d/v≠d := by
    intro he
    exact hne (mul_left_cancel (show d*v=d*1 by rw [←he,div_mul_cancel,mul_one];exact he.symm))
  have hm' : label F a*(d/v)∈restricted A := by
    rw [←mul_div_assoc,show label F a*d=label F b by unfold d; rw [mul_div_cancel]]
    exact hm
  have hr := rises hP hs hu ha hb h₁ h₂ hm'
  change value _ _ (↑(d/v) : ℂ) < value _ _ (↑(d/v/d) : ℂ) at hr
  rw [show d/v/d=v⁻¹ by rw [div_right_comm,div_self',one_div],←inv_div v d,value_inv _ _ (div_norm hu (hd.step hv)),
    value_inv _ _ (div_norm hu hv),neg_lt_neg_iff] at hr
  exact hr

end Turn

end Directions
