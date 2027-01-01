/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Separate.CGSeparateLimit
public import Profile31.CGSharpEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.LocalSize

/-! Five exact logarithmic asymptotics for freely varying transcendental
multipliers. The test minima permit an arbitrary marking choice at each size. -/

open Real Fibres

variable {q : ℕ → ℂ}

theorem sum_transcendental (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (mismatch (q k)) k (mark k):ℝ)*log k/k
      -log (log k)) atTop (nhds 1) :=
  Separate.sum_limit h mark

theorem worst_transcendental (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (worst (q k)) k (mark k):ℝ)*log k/k
      -log (log k)+log (log (log k))) atTop (nhds 0) :=
  Separate.worst_limit h mark

theorem worst_implicit (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => let M := (leastLoss (worst (q k)) k (mark k):ℝ)*log k/k
      M+log M-log (log k)) atTop (nhds 0) :=
  Separate.implicit_limit h mark

theorem sharp_profile {f : ℂ → Finset ℂ → ℕ}
    (hf : Sharp.SecondOrder (fun A q => f q A))
    (hs : ∀ᶠ k in atTop, Transcendental ℚ (q k)) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (f (q k)) k (mark k):ℝ)*log k/k
      -log (log k)) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 2,hf (ε/2) (by positivity),hs] with k hk hh ht
  obtain ⟨hl,hu⟩ := hh (q k)
  obtain ⟨A,h₀,h₁,ha,hA⟩ := hu ht.ne_zero
  obtain ⟨B,hb,hB⟩ := test_attained (f (q k)) hk (mark k)
  have hl' := hl ht B hb.1
  rw [hB] at hl'
  have hu' := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (least_le (f (q k)) (mark k) ha h₀ h₁))
    (log_natCast_nonneg k)).trans hA
  have hp : 0<(k:ℝ) := by positivity
  rw [Real.dist_eq,sub_zero,abs_lt]
  have ht₁ : log (log k)-ε/2 ≤ (leastLoss (f (q k)) k (mark k):ℝ)*log k/k :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hl')
  have ht₂ : (leastLoss (f (q k)) k (mark k):ℝ)*log k/k ≤ log (log k)+ε/2 :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm _ (k:ℝ)];exact hu')
  constructor <;> linarith only [ht₁,ht₂,he]

theorem pair_transcendental (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (either (q k)) k (mark k):ℝ)*log k/k
      -log (log k)) atTop (nhds 0) :=
  sharp_profile (f:=either) Sharp.pair_second h mark

theorem outer_transcendental (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (outer (q k)) k (mark k):ℝ)*log k/k
      -log (log k)) atTop (nhds 0) := by
  have he : (fun A q => outer q A)=Sharp.jointPrice := by
    funext A q
    unfold outer Sharp.jointPrice Tail.joint Fibres.ends
    rw [union_sdiff_distrib]
  exact sharp_profile (f:=outer) (by rw [he];exact Sharp.joint_second) h mark

theorem triangle_transcendental (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastExcess (triangle (q k)) k (mark k):ℝ)*log k/k
      -log (log k)) atTop (nhds 0) :=
  sharp_profile (f:=fun q A => excess A (triangle q)) Sharp.triangle_second h mark

end Directions.Critical.ComplexGap.LocalSize
