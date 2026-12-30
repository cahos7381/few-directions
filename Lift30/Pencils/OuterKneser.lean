/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdSteps
public import Lift30.Background.Orders.Corona28Period
public import Directions.Conic.JetMaximum

/-!
# The exact period of the mixed endpoint product
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


/-- The same period controls the two endpoint completions. -/
structure EndPeriod (A B : Finset ℂ) (h : ℕ) : Prop where
  pos : 0<h
  le : h≤(A*B).card
  period : Exact (A*B) h
  kneser : (fill A h).card + (fill B h).card ≤ (A*B).card+h

theorem EndPeriod.flip (e : EndPeriod A B h) : EndPeriod B A h := by
  constructor
  · exact e.pos
  · rw [mul_comm]; exact e.le
  · rw [mul_comm]; exact e.period
  · rw [mul_comm,add_comm (fill B _).card];exact e.kneser

theorem as_fill {U V : Finset ℂˣ} (hv : IsFiniteSubgroup V) :
    fill (coords U) V.card = coords (U*V) := by
  have hh := card_pos.mpr hv.nonempty
  have he : coords U * coords V = coords (U*V) := (image_mul (Units.coeHom ℂ)).symm
  rw [←he,hv.coords_eq_roots]
  ext y
  rw [in_fill hh,mem_mul]
  constructor
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    refine ⟨_,mem_coords.mpr hu,y/u,?_,mul_div_cancel₀ _ u.ne_zero⟩
    rw [mem_roots hh,div_pow,←hxy,div_self (pow_ne_zero _ u.ne_zero)]
  rintro ⟨x,hx,z,hz,rfl⟩
  exact ⟨_,hx,by rw [mul_pow,(mem_roots hh).mp hz,mul_one]⟩

theorem end_period (hu : UnitSet A) (hv : UnitSet B) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ h, EndPeriod A B h := by
  obtain ⟨X,rfl⟩ := exists_lift hu
  obtain ⟨Y,rfl⟩ := exists_lift hv
  have hx : X.Nonempty := card_pos.mp (by rw [←card_coords]; exact card_pos.mpr ha)
  have hy : Y.Nonempty := card_pos.mp (by rw [←card_coords]; exact card_pos.mpr hb)
  have hc : coords X * coords Y = coords (X*Y) := (image_mul (Units.coeHom ℂ)).symm
  let H := (X*Y).mulStabilizer
  have hg : IsFiniteSubgroup H := period_group (hx.mul hy)
  have hh : H.card ≤ (X*Y).card := by
    have hh := card_le_card_mul_left (t:=H) (hx.mul hy)
    rwa [show X*Y*H = X*Y from mul_mulStabilizer_eq_self (hx.mul hy)] at hh
  refine ⟨H.card,card_pos.mpr hg.nonempty,?_,?_,?_⟩
  · rwa [hc,card_coords]
  · rw [hc];exact full_order (hx.mul hy)
  rw [hc,as_fill hg,as_fill hg,card_coords,card_coords,card_coords]
  exact card_mul_stabilizer_add_le hx hy

theorem EndPeriod.push (e : EndPeriod A B h) (hu : UnitSet A) (hv : UnitSet B)
    (hx : x∈fill A h) (hy : y∈B) : x*y∈A*B := by
  rw [←e.period.periodic.fill e.pos (unit_mul hu hv)]
  obtain ⟨u,hU,he⟩ := (in_fill e.pos).mp hx
  exact (in_fill e.pos).mpr ⟨_,mul_mem_mul hU hy,by rw [mul_pow,mul_pow,he]⟩

theorem EndPeriod.escapes (e : EndPeriod A B h) (hu : UnitSet A) (hv : UnitSet B)
    (hx : x∈A) (hne : w ^ h ≠ x ^ h) :
    ∃ y∈A, ∀ z∈A, (w*y)^h ≠ (x*z)^h := by
  by_contra! hc
  have hX := unit_ne (hu _ hx)
  have hs : w/x ∈ roots h := by
    refine (e.period _).mp ?_
    intro p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hp
    obtain ⟨z,hz,he⟩ := hc a ha
    rw [←mul_assoc]
    refine e.push hu hv ((in_fill e.pos).mpr ⟨_,hz,?_⟩) hb
    rw [div_mul_eq_mul_div,div_pow,he,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hX)]
  rw [mem_roots e.pos,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hX)] at hs
  exact hne hs

end Directions.BandGap.Lift.Drop.Gram.Three
