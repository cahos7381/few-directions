/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDLocal
public import Facets31.Transverse.CGSharpDHeights

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Cancellation of the interior potential in the exact class sum. -/

open Real LocalSize Fibres

variable {d : ℕ} {q : ℂ} {v : Fin d → ℂ} {C : Coordinates q v}
  {B : Finset ℂ} {δ H W β θ : ℝ} {h : ℂ → ℝ}

theorem count (hd : 1≤d) (hq : q≠0) (hv : LinearIndependent ℚ v)
    (hh : Heights B (good B q v) C δ H h)
    (hδ : 0≤δ) (hβ : 0<β) (hθ : 0<θ)
    (hp : (d:ℝ)*θ+log (d.factorial:ℝ) ≤ (d:ℝ)*log W)
    (hH : H+β+δ≤W) (hz : 2*gap W β≤θ) :
    (B.card:ℝ)*((d:ℝ)*(1+θ)) ≤
      ((missed B q v).card:ℝ)*(W*(1+1/θ+4/θ^2)+(d:ℝ)*(1+θ)) + (B.card:ℝ)*(2*δ) := by
  let F (x : ℂ) := value W θ (h x+β)
  let G (y : ℂ) := value W θ (h y+β+δ)
  have hX : good B q v ⊆ B := good_subset ..
  have h₀ (x : ℂ) (hx : x∈B) : 0<h x+β := by linarith [hh.lower x hx]
  have h₁ (x : ℂ) (hx : x∈B) : h x+β+δ≤W := by linarith [hh.upper x hx]
  have h₂ (x : ℂ) (hx : x∈B) : h x+β≤W := by linarith [h₁ x hx]
  have h₃ (t : ℝ) (ht : β≤t) : 2*gap W t≤θ := by
    linarith only [hz,gap_anti W hβ ht]
  have hg (y : ℂ) (hy : y∈B) :
      (∑ x∈pred C (good B q v) y, (F x+(d:ℝ)*(1+θ))) ≤
        size B (lattice C) y*G y := by
    have ht : 0<h y+β+δ := by linarith [h₀ y hy]
    rcases (pred C (good B q v) y).eq_empty_or_nonempty with hP|hP
    · rw [hP,sum_empty]
      exact mul_nonneg (size_pos (lattice C) hy).le (value_nonneg hθ ht (h₁ y hy))
    obtain ⟨e,hc,he⟩ := pred_expansion hd hq hv hP
    rw [size,←hc,Nat.cast_add]
    refine local_class (h:=fun x => h x+β) hd
      (Expansion.of_power hd (card_pos.mpr hP) he) hθ hp ht (h₁ y hy)
      (h₃ _ (by linarith [hh.lower y hy])) ?_ ?_
    · intro x hx
      have h' := hX (mem_pred.mp hx).1
      exact ⟨h₀ x h',h₂ x h'⟩
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have hs := hh.step y hy hP
    dsimp only at hs
    linarith only [hs]
  have hu := charge hg
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  have hw := sum_le_sum (s:=B) fun y hy =>
    shifted hθ (h₀ y hy) hδ (h₁ y hy) (h₃ _ (by linarith [hh.lower y hy]))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hw
  have ht := hu.trans hw
  change (∑ x∈good B q v,F x) + _ ≤ (∑ y∈B,F y)+_ at ht
  have hs := sum_sdiff hX (f:=F)
  rw [complement] at hs
  have hm : (∑ x∈missed B q v,F x) ≤ ((missed B q v).card:ℝ)*(W*(1+1/θ+4/θ^2)) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => ?_
    have hy : x∈B := (mem_filter.mp hx).1
    exact value_cap hθ (h₀ x hy) (h₂ x hy)
  have he : ((missed B q v).card:ℝ)+((good B q v).card:ℝ)=B.card := by
    exact_mod_cast total B q v
  linarith only [ht,hs,hm,congrArg (·*((d:ℝ)*(1+θ))) he]

end Directions.Critical.ComplexGap.SharpD
