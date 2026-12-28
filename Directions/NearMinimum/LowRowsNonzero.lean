module

public import Directions.NearMinimum.LowRowsMissing

/-!
# The vertex sum cannot vanish at the exceptional residue
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

theorem linear_norm {w x z : ℂ} (hz : ‖z‖=1) (he : ‖w-z*x‖=1) :
    w*conj x - z*(w*conj w+x*conj x-1) + z^2*(x*conj w)=0 := by
  have h := unit_conj he
  rw [map_sub,map_mul] at h
  linear_combination -z*h + (z*x-w)*conj x*unit_conj hz

namespace SingleGap
variable (h : SingleGap X A V W)
include h

theorem nonzero : powerSum V 1 ≠ 0 := by
  intro ht
  have hv (a) (ha : a∈A) : valGap X V W a=powerSum W 1-(a:ℂ)*powerSum X 1 := by
    simp [h.first ha,par,ht]
  have hz := h.many
  have hc := force_quad (show 2<(raised A 1).card by rw [raised_one];omega)
    (t:=powerSum X 1*conj (powerSum W 1)) (w:=powerSum W 1*conj (powerSum X 1))
    (x:=powerSum W 1*conj (powerSum W 1)+powerSum X 1*conj (powerSum X 1)-1)
    (by
      intro a ha
      rw [pow_one]
      exact linear_norm (h.unit_start ha) (by rw [←hv _ ha];exact h.val_norm ha))
  rcases mul_eq_zero.mp hc.1 with he|he
  · apply h.changes
    intro a ha b hb
    rw [hv _ ha,hv _ hb,he,mul_zero,mul_zero]
  have hw : powerSum W 1=0 := by simpa using congrArg (conj : ℂ → ℂ) he
  have hj : (raised A 3).card=A.card := by
    have hu := h.large
    have hr := h.residue
    apply raised_three (m:=X.card-5) (by omega)
    intro a ha b hb
    apply h.fixed_scaled ha hb
    rw [hv _ ha,hv _ hb,hw]
    ring
  apply force_third h.three (show 2<(raised A 3).card by rw [hj];omega) ht
    (w:=powerSum W 3) (x:=powerSum X 3-powerSum X 1^3)
  intro a ha
  have he := h.equation ha 3
  rw [hv _ ha,hw,par] at he
  linear_combination -he

end SingleGap

end CompleteViews.Floor

end Directions
