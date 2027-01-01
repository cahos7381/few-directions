/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.TBLift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Basis

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}

variable {B : Finset (Grid d)}

theorem unique (hi : AlgebraicIndependent ℚ q) (hm : 0<m)
    {a b : Grid d} (he : (mono q a)^m = (mono q b)^m) : a=b := by
  rw [←mono_nsmul,←mono_nsmul] at he
  have hab := inj hi he
  funext i
  have h := congrFun hab i
  simp only [Pi.smul_apply,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by positivity : (m:ℤ)≠0) h

theorem generate (hi : AlgebraicIndependent ℚ q) (hq : ∀ i, q i ∈ generated L) (hm : 0<m)
    (hB : ∀ x∈L, ∃ b∈B, x^m = (mono q b)^m) :
    AddSubgroup.closure (B : Set (Grid d)) = ⊤ := by
  let U := AddSubgroup.closure (B : Set (Grid d))
  have hall (x : ℂ) (hx : x∈generated L) : ∃ b ∈ U, x^m = (mono q b)^m := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx|hx
      · obtain ⟨b,hb,hu⟩ := hB x hx
        exact ⟨b,AddSubgroup.subset_closure hb,hu⟩
      obtain ⟨b,hb,hu⟩ := hB x⁻¹ (Set.mem_inv.mp hx)
      exact ⟨-b,U.neg_mem (AddSubgroup.subset_closure hb),by
        rw [mono_neg,inv_pow,←hu,inv_pow,inv_inv]⟩
    | one => exact ⟨0,U.zero_mem,by rw [mono_zero]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,hu⟩ := hx
      obtain ⟨b,hb,hv⟩ := hy
      exact ⟨a+b,U.add_mem ha hb,by rw [mono_add hi,mul_pow,mul_pow,hu,hv]⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,h⟩ := hall _ (mono_mem hq a)
  rw [unique hi hm h]
  exact hb

theorem root_factor (hi : AlgebraicIndependent ℚ q) (hq : ∀ i, q i ∈ generated L)
    (hp : ∀ x ∈ generated L, x^m=1 → x^f=1)
    {x : ℂ} (hx : x∈L) {b : Grid d} (he : x^m = (mono q b)^m) :
    ∃ τ : ℂ, τ^f=1 ∧ x = τ*mono q b := by
  have hn : mono q b ≠ 0 := prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (base_ne hi i)
  refine ⟨x/mono q b,hp _ ?_ ?_,(div_mul_cancel₀ _ hn).symm⟩
  · rw [div_eq_mul_inv]
    exact mul_mem (gen hx) (inv_mem (mono_mem hq b))
  rw [div_pow,he,div_self (pow_ne_zero _ hn)]

end Toric.Basis

end ComplexGap


end Directions.Critical
