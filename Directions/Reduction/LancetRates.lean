module

public import Directions.Reduction.LancetSamples

/-!
# The direction ratio and constant growth rate from the cubic envelope
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

open Filter
open scoped Topology
variable {ι : Type*} {L : Filter ι} {U : ι → Sample} {F : ℂ → ℝ}

def Regime (L : Filter ι) (U : ι → Sample) :=
  (∀ᶠ i in L, good (U i)) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L,
    ((U i).size:ℝ) ≤ δ*(U i).points.card ∧
    2*((lines (U i).points).card:ℝ)+3 ≤ (3+δ)*(U i).points.card

theorem regime_small (h : Regime L U) :
    Small L (family ∘ U) (scale ∘ U) := by
  intro δ hd
  filter_upwards [h.1,h.2 (δ/2) (by positivity)] with i hg he
  intro p hp
  have hh := degree_excess hg hp (by positivity : 0 < δ/2) he.1 he.2
  rw [show 2*(δ/2) = δ by ring] at hh
  exact hh

theorem regime_constant [L.NeBot] (h : Regime L U)
    (hf : Envelope L (family ∘ U) (scale ∘ U) F)
    (hx : x.im ≠ 0) (hy : y.im ≠ 0) : F x = F y := by
  apply envelope_eq hf (regime_small h) _ hy hx
  filter_upwards [h.1] with i hi using scale_pos hi

theorem regime_lower (h : Regime L U)
    (hf : Envelope L (family ∘ U) (scale ∘ U) F) :
    ∀ᶠ i in L, 3*(U i).points.card ≤ 2*(U i).size+2*(lines (U i).points).card+1 := by
  obtain ⟨_,_,hw⟩ := hf I (by simp) 1 (by norm_num)
  filter_upwards [h.1,hw] with i hg he
  obtain ⟨p,hp,hb⟩ := he.1
  exact necessary_size hg hp (t:=I) (by simp) ((Real.exp_pos _).trans_le hb)

theorem regime_ratio (h : Regime L U)
    (hf : Envelope L (family ∘ U) (scale ∘ U) F) :
    Tendsto (fun i => ((lines (U i).points).card:ℝ)/(U i).points.card) L (𝓝 (3/2)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hd : 0 < (3-2*a)/4 := by linarith
    filter_upwards [h.1,h.2 _ hd,regime_lower h hf] with i hi hg hr
    have hp : 0 < ((U i).points.card:ℝ) := Nat.cast_pos.mpr hi.2.1
    have hs : 1 ≤ ((U i).size:ℝ) := by exact_mod_cast hi.2.2.1
    have hr' : 3*((U i).points.card:ℝ) ≤ 2*(U i).size+2*(lines (U i).points).card+1 :=
      by exact_mod_cast hr
    exact (lt_div_iff₀ hp).mpr (by linarith only [hr',hs,hg.1,mul_pos hd hp])
  · intro b hb
    filter_upwards [h.1,h.2 (2*b-3) (by linarith)] with i hi hg
    have hp : 0 < ((U i).points.card:ℝ) := Nat.cast_pos.mpr hi.2.1
    exact (div_lt_iff₀ hp).mpr (by linarith only [hg.2])

end Lancet

end Directions
