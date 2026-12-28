module

public import Directions.Conic.SpinTrack

/-!
# Geometric motion from two alternative chord positions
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

theorem Track.drift (hP : Regular P) (hs : coords A ⊆ P.image F)
    (hu : ∀ x∈coords A, ‖x‖=1)
    (ha : At P i a) (hb : At P (i+1) b)
    (hd : Track A (label F a) (label F b)) :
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
