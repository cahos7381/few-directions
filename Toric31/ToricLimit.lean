/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricFrame
public import Toric31.ToricUpper
public import Toric31.ToricGrowth
public import Toric31.ToricBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

theorem lower (h : Base T p z) (hn : ¬Flat T) (hc : Coordinates (ratios T p) q f B)
    (hd : 0<d) (hκ : 0<κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (ha : a<rate d f (rank T p z) κ) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k → a<Free.value d k (excess A T) := by
  obtain ⟨C,M,u,hu⟩ := frames h hc
  have hr := Nat.mul_pos (positive h hn) (Nat.totient_pos.mpr hc.pos)
  unfold rate at ha
  rw [←Nat.cast_mul] at ha
  filter_upwards [lower_twisted hd hr C M hc.origin hc.generate hκ hg ha,
    eventually_ge_atTop 2] with k hl hk A hA
  exact hl hA (hu A (by omega)).some

def Limit (T : Finset Point) (d : ℕ) (a : ℝ) :=
  ∀ mark : ℕ → Bool, Tendsto (fun k : ℕ => Free.value d k (leastExcess T k (mark k)))
    atTop (𝓝 a)

/-- The leading constant is the product of a transverse dimension, a
cyclotomic degree, a dimension factor and the lattice volume of the exponents. -/
theorem exact_limit (h : Base T p z) (hn : ¬Flat T) (hc : Coordinates (ratios T p) q f B)
    (hd : 0<d) (hκ : 0<κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ)) :
    Limit T d (rate d f (rank T p z) κ) := by
  obtain ⟨κ',_,hg',ha⟩ := hc.growth hd
  obtain rfl := tendsto_nhds_unique hg hg'
  intro mark
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2,lower h hn hc hd hκ hg ha] with k hk hh
    obtain ⟨A,⟨hA,_⟩,he⟩ := minimum_attained T hk (mark k)
    rw [←he]
    exact hh A hA
  intro a hh
  filter_upwards [upper h hc hd hκ ha hh {0,1},
    loglog_top.eventually (eventually_gt_atTop 0)] with k hu hl
  obtain ⟨A,hw,hA,hv⟩ := hu
  have hm := minimum_le hA (hw (by simp)) (hw (by simp)) T (mark k)
  exact (Free.value_mono hl hm d).trans_lt hv


end Toric

end ComplexGap

end Directions.Critical
