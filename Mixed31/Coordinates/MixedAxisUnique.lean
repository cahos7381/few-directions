/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The primitive algebraic axis is intrinsic up to phase and inversion. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Shape

namespace Coordinates

variable {x : ℂ} {d' f' : ℕ} {u' : ℂ} {q' : Fin d' → ℂ}
    {B' : Finset (Grid (d'+1))}

theorem axis_mem (h : Coordinates L u q f B) : u∈generated L := by
  simpa using h.free 0

theorem order_eq (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    f=f' := by
  have he : phases f=phases f' := by
    ext z
    rw [phase_iff h.pos,phase_iff h'.pos,h.intrinsic,h'.intrinsic]
  exact (phase_card h.pos).symm.trans ((congrArg Finset.card he).trans (phase_card h'.pos))

theorem vertical_iff (h : Coordinates L u q f B) :
    x∈generated L ∧ IsAlgebraic ℚ x ↔ ∃ t : ℤ,∃ z : ℂ,z^f=1 ∧ x=z*u^t := by
  constructor
  · rintro ⟨hx,ha⟩
    obtain ⟨a,z,hz,he⟩ := h.decompose hx
    let b : Grid d := fun i => a i.succ
    rw [mono_cons,←mul_assoc] at he
    have hz₀ := phase_ne h.pos ((phase_iff h.pos).mpr hz)
    have hz' : IsAlgebraic ℚ z := IsAlgebraic.of_pow h.pos (by rw [hz];exact isAlgebraic_one)
    have h₀ := mul_ne_zero hz₀ (zpow_ne_zero (a 0) h.base_ne)
    have hb : IsAlgebraic ℚ (mono q b) := by
      have hl := (hz'.mul (SplitAxis.algebraic_power h.algebraic (a 0))).inv.mul ha
      rw [he,inv_mul_cancel_left₀ h₀] at hl
      exact hl
    have hq : AlgebraicIndependent ℚ q :=
      h.independent.restrictScalars (algebraMap ℚ ℚ⟮u⟯).injective
    have := isAlgebraic_adjoin_simple hb.isIntegral
    have hi := hq.extendScalars ℚ⟮mono q b⟯
    have hb₀ : b=0 := by
      apply laurent_separate hi (⟨_,mem_adjoin_simple_self ℚ (mono q b)⟩ : ℚ⟮mono q b⟯)
      rw [Toric.Basis.mono_zero,mul_one]
    refine ⟨a 0,z,hz,he.trans ?_⟩
    change z*u^(a 0)*mono q b=z*u^(a 0)
    rw [hb₀,Toric.Basis.mono_zero,mul_one]
  rintro ⟨t,z,hz,rfl⟩
  exact ⟨mul_mem (h.roots z hz) (Toric.Basis.zpow_mem h.axis_mem t),
    (IsAlgebraic.of_pow h.pos (by rw [hz];exact isAlgebraic_one)).mul
      (SplitAxis.algebraic_power h.algebraic t)⟩

theorem axis_change (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    ∃ z : ℂ,z^f=1 ∧ (u'=z*u ∨ u'=z*u⁻¹) := by
  obtain ⟨s,z,hz,he⟩ := h.vertical_iff.mp ⟨h'.axis_mem,h'.algebraic⟩
  obtain ⟨t,w,hw,he'⟩ := h'.vertical_iff.mp ⟨h.axis_mem,h.algebraic⟩
  rw [←h.order_eq h'] at hw
  have hu : u = (w*z^t)*u^(s*t) := by
    rw [he,mul_zpow,←mul_assoc,←zpow_mul] at he'
    exact he'
  have hh := congrArg (·^f) hu
  have ht : (z^t)^f=1 := by
    rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,hz,one_zpow]
  rw [mul_pow,mul_pow,hw,ht,one_mul,one_mul,←zpow_natCast,←zpow_natCast,←zpow_mul] at hh
  have hf := h.pos
  have hst : s*t=1 := mul_right_cancel₀ (by positivity : (f:ℤ)≠0)
    (by rw [one_mul];exact (base_powers h.base_ne h.infinite hh).symm)
  refine ⟨z,hz,?_⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hst with rfl | rfl
  · exact Or.inl (by simpa using he)
  exact Or.inr (by simpa using he)

end Coordinates

end Mixed

end ComplexGap

end Directions.Critical
