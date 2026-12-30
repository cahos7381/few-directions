/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdCoordinates
/-!
# Explicit field tests for the single and triangular layers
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


theorem compatible_one (hu : ‖g‖=1) (hg : Aperiodic g) : Compatible K 1 g ↔ g.re∈K := by
  constructor
  · rintro ⟨_,_,_,hx,_⟩
    exact hx.1
  intro h
  obtain ⟨u,hu,hs,hg,hr⟩ := (compatible_two hu hg).mpr h
  refine ⟨u,hu,hs,hg,fun w hw => hr _ ?_⟩
  have he := (mem_roots (by decide : 0<1)).mp hw
  rw [pow_one] at he
  rw [he]
  exact one_mem_roots (by decide)

theorem compatible_triangle : Compatible K 3 g ↔ Compatible K 6 g := by
  constructor
  · rintro ⟨u,hu,hs,hg,hr⟩
    refine ⟨u,hu,hs,hg,?_⟩
    intro w hw
    have he : (w^3)^2=(1:ℂ)^2 := by
      rw [←pow_mul,(mem_roots (by decide : 0<6)).mp hw,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact hr _ ((mem_roots (by decide)).mpr e)
    have hh : -w∈roots 3 := (mem_roots (by decide)).mpr (by rw [(by decide : Odd 3).neg_pow,e,neg_neg])
    obtain ⟨hv,b,hb,eh⟩ := hr _ hh
    simp only [Complex.neg_re,Complex.neg_im] at hv eh
    exact ⟨by simpa using K.neg_mem hv,-b,K.neg_mem hb,by rw [neg_mul,←eh,neg_neg]⟩
  rintro ⟨u,hu,hs,hg,hr⟩
  refine ⟨u,hu,hs,hg,fun w hw => hr _ ((mem_roots (by decide)).mpr ?_)⟩
  rw [show 6=3*2 by decide,pow_mul,(mem_roots (by decide : 0<3)).mp hw,one_pow]

theorem compatible_three :
    Compatible K 3 g ↔ g.re∈K ∧ ∃ b∈K, g.im=b*Real.sqrt 3 :=
  compatible_triangle.trans compatible_six

end Directions.BandGap.Lift.Drop.Gram.Three
