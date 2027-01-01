/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap

/-! The first two terms for escape under d+1 independent similarities:
a uniform lower estimate in the full range d² ≤ log k. -/

open IntermediateField Real

theorem simplex_lower_uniform {d : ℕ} {A : Finset ℂ} {q : ℂ} {v : Fin d → ℂ}
    (hd : 1≤d) (hk : 2≤A.card) (hl : 64≤log (log A.card))
    (ha : (d:ℝ)^2≤log A.card) (hs : Transcendental ℚ q) (hv : LinearIndependent ℚ⟮q⟯ v) :
    (A.card:ℝ)*((d:ℝ)*log (log A.card)-log (d.factorial:ℝ)-16*d/log (log A.card)) ≤
      ((A.filter fun x => ∃ b∈insert 0 (univ.image v), q*x+b∉A).card:ℝ)*log A.card :=
  SharpD.finite hd hk hl ha hs.ne_zero (Fibres.of_transcendental hs _) hv

theorem simplex_lower_second {d : ℕ} (hd : 1≤d) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, Transcendental ℚ q →
      ∀ v : Fin d → ℂ, LinearIndependent ℚ⟮q⟯ v → ∀ A : Finset ℂ, A.card=k →
        (k:ℝ)*((d:ℝ)*log (log k)-log (d.factorial:ℝ)-ε) ≤
          ((A.filter fun x => ∃ b∈insert 0 (univ.image v), q*x+b∉A).card:ℝ)*log k := by
  have h : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => log (log (k:ℝ))) atTop atTop := tendsto_log_atTop.comp h
  have ht : Tendsto (fun k : ℕ => 16*(d:ℝ)/log (log k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hl
  filter_upwards [eventually_ge_atTop 2,h.eventually (eventually_ge_atTop ((d:ℝ)^2)),
    hl.eventually (eventually_ge_atTop 64),ht.eventually (ge_mem_nhds he)]
    with k hk ha h₁ h₂ q hs v hv A hA
  subst k
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) (Nat.cast_nonneg _)).trans
    (simplex_lower_uniform hd hk h₁ ha hs hv)

end Directions.Critical.ComplexGap
