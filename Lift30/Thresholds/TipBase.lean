/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearCompare
public import Lift30.Background.Orders.Corona28Class
public import Lift30.Background.Orders.Corona28Inverse
public import Directions.Arithmetic.Corona28Quotient

/-!
# The periodic completion as a maximal set on the circle
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

/-- A completed set in a unit-circle chart. -/
structure Solid (X : Finset ℂ) (K : IntermediateField ℚ ℝ) (r : ℕ) : Prop where
  unit : UnitSet X
  over : Over K X
  admissible : Admissible K r
  large : 5≤r
  balance : (X*X).card+r=2*X.card
  period : Periodic X r
  exact : Exact (X*X) r
  maximal : ∀ Y, X⊆Y → UnitSet Y → (Y*Y).card≤(X*X).card → Y⊆X

theorem full_codes (hu : UnitSet X) (hm : (X*X).card+5 ≤ 2*X.card) :
    codes X=(X*X).image (-·) :=
  (unit_frame hu (by rw [card_lines];have := codes_le_square hu;omega)).1

theorem solid_of_completion (hh : OrbitFill P Q K q r F) (hp : Over K P)
    (hr : 5≤r) : Solid (Q.image F) K r := by
  have hi := hh.hull.intermediate hh.hull.sub (Subset.refl _)
  have hx := hi.affine F
  have hb : (codes (Q.image F)).card+r=2*(Q.image F).card := by
    rw [card_codes_affine,←card_lines,←hh.hull.same,card_image_of_injective _ F.injective]
    exact hh.saving
  have he := codes_eq_square hh.unit (by omega)
  have hs := full_codes hh.unit (by omega)
  have hd := exact_neg hh.exact
  rw [hs,image_image] at hd
  simp only [Function.comp_def,neg_neg,image_id'] at hd
  refine ⟨hh.unit,over_image (hh.hull.over hp) F,hh.admissible,hr,by omega,
    hh.periodic,hd,?_⟩
  intro Y hY hu hm
  have hg : General Y := (show OnEllipse Y from ⟨AffineEquiv.refl ℝ ℂ,hu⟩).general
  exact hx.maximal Y hY hg (by rw [card_lines,card_lines,he];exact (codes_le_square hu).trans hm)

namespace Solid

variable (o : Solid X K r)
include o

theorem pos : 0<r := by have := o.large;omega

theorem nonempty : X.Nonempty := card_pos.mp (by have := o.balance;have := o.large;omega)

theorem small : (X*X).card<2*X.card := by have := o.balance;have := o.large;omega

theorem square : codes X=(X*X).image (-·) :=
  full_codes o.unit (by have := o.balance;have := o.large;omega)

theorem product (hx : x∈X) (hy : y∈X) : -(x*y)∈codes X :=
  o.square.symm ▸ mem_image_of_mem _ (mul_mem_mul hx hy)

theorem exact_codes : Exact (codes X) r := by rw [o.square];exact exact_neg o.exact

/-- Coordinates of every quotient in the two real axes defined by a root. -/
theorem ratio (hw : IsPrimitiveRoot w r) (hx : x∈X) (hy : y∈X) :
    Axes K w.im (x/y) := by
  have ha := o.admissible
  have hw' := (mem_roots o.pos).mpr hw.pow_eq_one
  have hu := roots_unit o.pos hw'
  have hz := o.product hy hy
  have hl := o.exact_codes.periodic
  have hwz := hl _ hw' _ hz
  have hi : (x/y)*(-(y*y))∈codes X := by
    rw [mul_neg,←mul_assoc,div_mul_cancel₀ _ (unit_ne (o.unit _ hy))]
    exact o.product hx hy
  have hj := hl _ hw' _ hi
  have hxy : ‖x/y‖=1 := by rw [norm_div,o.unit _ hx,o.unit _ hy,div_one]
  have hn := hw.ne_one (by have := o.large;omega)
  let F := AffineEquiv.refl ℝ ℂ
  have he : X.image F=X := by simp [F]
  have hm : ∀ {v : ℂ}, ‖v‖=1 → v*(-(y*y))∈codes X → w*(v*(-(y*y)))∈codes X → v.re∈K := by
    intro v hv h₁ h₂
    exact real_square o.over F hu hn (axes_primitive ha hw).1 hv
      (by rw [he];exact hz) (by rw [he];exact hwz) (by rw [he];exact h₁) (by rw [he];exact h₂)
  refine axes_of_mul_re ha hw (hm hxy hi hj) ?_
  rw [←mul_assoc] at hj
  exact hm (by rw [norm_mul,hu,hxy,one_mul]) hj (hl _ hw' _ hj)

end Solid

end Directions.BandGap.Lift.Drop.Tips

