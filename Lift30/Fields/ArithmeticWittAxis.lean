/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittMixed

/-!
# The tangent coordinate and its reduction
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

open scoped ComplexConjugate

def axis (x : ℂ) := (1-x)⁻¹

theorem scalar (ht : Through p 1 1) (ho : ‖p‖≠1)
    (hu : Through p x y) (hx : x≠1) (hy : y≠1) :
    axis x + axis y = conj p/(conj p-1) := by
  have hn : conj p-1≠0 := by
    intro he
    apply ho
    rw [← Complex.norm_conj,sub_eq_zero.mp he,norm_one]
  have hx' := sub_ne_zero.mpr hx.symm
  have hy' := sub_ne_zero.mpr hy.symm
  unfold axis
  unfold Through at *
  field_simp
  linear_combination ht-hu

theorem square_axis (hx : x≠1) (hσ : σ x=x^2) : positive σ (axis x) := by
  have hn : 1-σ x≠0 := sub_ne_zero.mpr (fun h => hx (σ.injective (h.symm.trans (map_one _).symm)))
  rw [hσ] at hn
  have hx' := sub_ne_zero.mpr hx.symm
  unfold positive delta axis
  simp only [map_inv₀,map_sub,map_one,hσ]
  field_simp
  ring

theorem minus_axis (hx : x≠1) (hσ : σ x= -x^2) : negative σ (axis x) := by
  have hn : 1-σ x≠0 := sub_ne_zero.mpr (fun h => hx (σ.injective (h.symm.trans (map_one _).symm)))
  rw [hσ] at hn
  have hx' := sub_ne_zero.mpr hx.symm
  unfold negative delta axis
  simp only [map_inv₀,map_sub,map_one,hσ]
  field_simp
  ring

def residue (ρ : Integers →+* κ) (hh : 0<h) (x : ℂ) : κ :=
  if hx : x∈Directions.roots h then ρ (lift hh hx) else 0

omit [CharP κ 2] in
theorem residue_root (hh : 0<h) (hx : x∈Directions.roots h) :
    residue ρ hh x=ρ (lift hh hx) := dite_eq_left hx

omit [CharP κ 2] in
theorem residue_one (hh : 0<h) : residue ρ hh 1=1 := by
  have hx : (1:ℂ)∈Directions.roots h := (mem_roots hh).mpr (one_pow _)
  rw [residue_root hh hx,show lift hh hx=1 by apply Subtype.ext;rfl,map_one]

theorem separation (hm : Odd m) (hh : 0<2*m) (hx : x∈Directions.roots (2*m))
    (hy : y∈Directions.roots (2*m)) (he : residue ρ hh x=residue ρ hh y) : x=y ∨ x= -y := by
  rw [residue_root hh hx,residue_root hh hy] at he
  exact separate ρ two hm hh hx hy he

def angle (ρ : Integers →+* κ) (hh : 0<h) (x : ℂ) := (1-residue ρ hh x)⁻¹

omit [CharP κ 2] in
theorem angle_inj (hh : 0<h) (he : angle ρ hh x=angle ρ hh y) :
    residue ρ hh x=residue ρ hh y := sub_right_injective (inv_injective he)

theorem angle_clear (hm : Odd m) (hh : 0<2*m) (hx : x∈Directions.roots (2*m))
    (h₁ : x≠1) (h₂ : x≠ -1) :
    1-residue ρ hh x≠0 ∧ angle ρ hh x≠0 ∧ angle ρ hh x≠1 ∧ Red ρ (axis x) (angle ρ hh x) := by
  have hu : 1-residue ρ hh x≠0 := by
    intro he
    exact (separation hm hh hx ((mem_roots hh).mpr (one_pow _))
      ((sub_eq_zero.mp he).symm.trans (residue_one hh).symm)).elim h₁ h₂
  refine ⟨hu,inv_ne_zero hu,?_,(Red.one.sub ?_).inv hu⟩
  · unfold angle
    rw [inv_ne_one]
    intro e
    have hz : residue ρ hh x=0 := by linear_combination -e
    rw [residue_root hh hx] at hz
    exact reduced_nonzero ρ hh hx hz
  rw [residue_root hh hx]
  exact Red.integral (lift hh hx)

theorem force_product (hm : Odd m) (hh : 0<2*m) (hx : x∈Directions.roots (2*m))
    (hy : y∈Directions.roots (2*m)) (h₁ : 1-residue ρ hh x≠0) (h₂ : 1-residue ρ hh y≠0)
    (he : angle ρ hh x + angle ρ hh y=1) :
    x*y=1 ∨ x*y= -1 := by
  have hq : residue ρ hh x*residue ρ hh y=1 := by
    unfold angle at he
    field_simp at he
    linear_combination -he
  have hr := mul_mem_roots hh hx hy
  apply separation (ρ:=ρ) hm hh hr ((mem_roots hh).mpr (one_pow _))
  rw [residue_root hh hr,residue_one,show lift hh hr=lift hh hx*lift hh hy by apply Subtype.ext;rfl,
    map_mul]
  rwa [residue_root hh hx,residue_root hh hy] at hq

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
