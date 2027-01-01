/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpLocal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Sum the class inequalities and cancel all interior potential
terms. Only the sites counted by the two-map escape remain. -/

open Real Taper

variable {B : Finset ℂ} {q : ℂ} {δ H W D C : ℝ} {h : ℂ → ℝ}

theorem complement (B : Finset ℂ) (q : ℂ) : B \ good B q = Taper.missed B q := by
  ext x
  simp only [Finset.mem_sdiff,good,Taper.missed,mem_filter]
  tauto

theorem count (hq : q≠0) (hh : Heights B (good B q) q δ H h)
    (hδ : 0≤δ) (hD : 0<D) (hC : D+1≤C) (hC' : exp D*(1+log W)≤C)
    (hW : 1≤W) (hH : H+δ+1≤W) :
    (B.card:ℝ)*(1+log W) ≤
      ((Taper.missed B q).card:ℝ)*(H+W/D+C+1+log W) + (B.card:ℝ)*(δ*(1+log W/D)) := by
  let F (x : ℂ) := potential W D C (h x)
  let G (y : ℂ) := potential W D C (h y+δ)
  have hX : good B q ⊆ B := filter_subset ..
  have h₁ (x : ℂ) (hx : x∈B) : h x+δ+1≤W := by linarith [hh.upper x hx]
  have h₂ (x : ℂ) (hx : x∈B) : h x+1≤W := by linarith [h₁ x hx]
  have h₃ : 0≤C := by linarith
  have hf (x : ℂ) (hx : x∈good B q) : 0≤F x+(1+log W) :=
    add_nonneg (potential_nonneg hD h₃ (hh.lower _ (hX hx)) (h₂ _ (hX hx)))
      (add_nonneg zero_le_one (log_nonneg hW))
  have hg (y : ℂ) (hy : y∈B) :
      (∑ x∈pred (good B q) q y, (F x+(1+log W))) ≤
        (((pred (good B q) q y).card:ℝ)+1)*G y := by
    rcases (pred (good B q) q y).eq_empty_or_nonempty with hz|hz
    · rw [hz,sum_empty]
      exact mul_nonneg (by positivity) (potential_nonneg hD h₃
        (add_nonneg (hh.lower _ hy) hδ) (h₁ _ hy))
    exact local_class hz (fun x hx => hh.lower _ (hX (mem_pred.mp hx).1))
      hD hC hC' (h₁ _ hy) (hh.step y hy hz)
  have hu := charge hq hf hg
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  have hv := sum_le_sum (s:=B) fun y hy => potential_shift hD (hh.lower y hy) hδ C W
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hv
  have ht := hu.trans hv
  change (∑ x∈good B q, F x) + _ ≤ (∑ y∈B, F y)+_ at ht
  have hs := sum_sdiff hX (f:=F)
  rw [complement] at hs
  have hm : (∑ x∈Taper.missed B q, F x) ≤ ((Taper.missed B q).card:ℝ)*(H+W/D+C) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => ?_
    have hy : x∈B := (mem_filter.mp hx).1
    exact (potential_cap hD (hh.lower _ hy) (h₂ _ hy) C).trans
      (by gcongr;exact hh.upper _ hy)
  have he : ((good B q).card:ℝ)+((Taper.missed B q).card:ℝ)=B.card := by
    exact_mod_cast good_total B q
  linarith only [ht,hs,hm,he,congrArg (·*log W) he]

end Directions.Critical.ComplexGap.Sharp
