/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Incidence.MITransition

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

namespace Coordinates

theorem algebraic_support (h : Coordinates L u q f B) {a : Grid (d+1)}
    (ha : IsAlgebraic ℚ (mono (Fin.cons u q) a)) : (fun i => a i.succ)=(0:Grid d) := by
  let K := algebraicClosure ℚ ℂ
  have hi := (h.independent.restrictScalars (algebraMap ℚ ℚ⟮u⟯).injective).extendScalars K
  rw [mono_cons] at ha
  have hm : u∈K := mem_algebraicClosure_iff.mpr h.algebraic
  have hh : mono q (fun i => a i.succ)∈K := by
    have hh := div_mem (mem_algebraicClosure_iff.mpr ha) (zpow_mem hm (a 0))
    rwa [mul_div_cancel_left₀ _ (zpow_ne_zero _ h.base_ne)] at hh
  exact laurent_separate hi ⟨_,hh⟩ (by rw [Toric.Basis.mono_zero,mul_one])

theorem algebraic_power (h : Coordinates L u q f B) (hx : x∈generated L)
    (ha : IsAlgebraic ℚ x) : ∃ j : ℤ,x^f=(u^f)^j := by
  obtain ⟨a,he⟩ := h.power hx
  rw [←h.mono_multiple] at he
  have hs := h.algebraic_support (he ▸ ha.pow f)
  refine ⟨a 0,?_⟩
  rw [he,mono_cons,hs,Toric.Basis.mono_zero,mul_one,Pi.smul_apply,nsmul_eq_mul,
    zpow_mul,zpow_natCast]

theorem transition_axis_mem (h : Coordinates L u q f B) : u∈generated L := by
  simpa using h.free 0

theorem axis_power (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    u'^f=u^f ∨ u'^f=(u^f)⁻¹ := by
  obtain rfl := h.transition_order_eq h'
  obtain ⟨a,ha⟩ := h.algebraic_power h'.transition_axis_mem h'.algebraic
  obtain ⟨b,hb⟩ := h'.algebraic_power h.transition_axis_mem h.algebraic
  have he : a*b=1 := by
    have hf : (f:ℤ)≠0 := Nat.cast_ne_zero.mpr h.pos.ne'
    apply mul_left_cancel₀ hf
    apply base_powers h.base_ne h.infinite
    dsimp only
    rw [mul_one,zpow_mul,zpow_natCast,zpow_mul,←ha,hb.symm]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl|rfl
  · exact Or.inl (by simpa using ha)
  exact Or.inr (by simpa using ha)

theorem axis_unique (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    ∃ τ : ℂ, τ^f=1 ∧ (u'=τ*u ∨ u'=τ*u⁻¹) := by
  rcases h.axis_power h' with he | he
  · exact ⟨u'/u,by rw [div_pow,he,div_self (pow_ne_zero _ h.base_ne)],
      Or.inl (div_mul_cancel₀ _ h.base_ne).symm⟩
  exact ⟨u'/u⁻¹,by rw [div_pow,he,inv_pow,div_self (inv_ne_zero (pow_ne_zero _ h.base_ne))],
    Or.inr (div_mul_cancel₀ _ (inv_ne_zero h.base_ne)).symm⟩

theorem transition_axis (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B')
    {E : Grid (d+1) ≃ₗ[ℤ] Grid (d'+1)}
    (ht : ∀ a, (mono (Fin.cons u q) a)^f=(mono (Fin.cons u' q') (E a))^f) :
    E (unit 0)=unit 0 ∨ E (unit 0) = -unit 0 := by
  obtain rfl := h.transition_order_eq h'
  have h0 := ht (unit 0)
  rw [mono_at_unit,Fin.cons_zero] at h0
  rcases h.axis_power h' with he | he
  · left
    apply h'.power_injective
    dsimp only
    rw [←h0,mono_at_unit,Fin.cons_zero,he]
  right
  apply h'.power_injective
  dsimp only
  rw [←h0,Toric.Basis.mono_neg,mono_at_unit,Fin.cons_zero,inv_pow,he,inv_inv]

end Coordinates

end Mixed

end ComplexGap


end Directions.Critical
