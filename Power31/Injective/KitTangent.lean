/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitRepair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

abbrev tangent (x : State B) (L : ℝ) :=
  Tangent (along x L) (whenAt x L) (joins x L)

theorem edge_eq (D : Kit x L) :
    ∀ p q a, joins x L p q a → high x L p-high x L q =
      whenAt x L a*(along x L p-along x L q) :=
  fun _ _ _ h => D.drawn.cross h

theorem two (D : Kit x L) : ∃ p q : people x L, p ≠ q :=
  ⟨⟨0,D.large.seen 0⟩,⟨1,D.large.seen 1⟩,fun he =>
    (by decide : (0:ℤ) ≠ 1) (congrArg Subtype.val he)⟩

/-- Apply the exact repair argument to a one-parameter tangent rescaling.
A nonzero slope mark would grow unboundedly while all seed marks vanish. -/
theorem extend_zero (D : Kit x L) (hd : tangent x L A U c)
    (hz : ∀ k ∈ labelWindow (whenAt x L) D.W D.start, c k = 0) :
    ∀ k, c k = 0 := by
  have hr : Exact.ErrorSystem (atTop : Filter ℝ) (along x L) (high x L)
      (whenAt x L) (joins x L) (fun i _ => along x L i) (fun i n => A i*n)
      (fun i n => U i*n) (fun k n => c k*n) := by
    refine ⟨D.drawn.along_injective L,D.edge_eq,fun _ => tendsto_const_nhds,?_⟩
    intro i j k hk
    filter_upwards with n
    linear_combination n * hd i j k hk
  obtain ⟨p,q,hpq⟩ := D.two
  obtain ⟨_,_,_,_,hh⟩ := hr.repaired D.repair (fun k hk => by
    refine ⟨0,?_⟩
    simp only [hz k hk,zero_mul]
    exact tendsto_const_nhds) hpq
  intro k
  obtain ⟨a,ha⟩ := hh k
  by_contra hn
  have ht : Tendsto (fun n : ℝ => |c k| * n) atTop atTop :=
    tendsto_id.const_mul_atTop (abs_pos.mpr hn)
  obtain ⟨n,h₁,h₂,h₃⟩ := ((ha.abs.eventually (gt_mem_nhds
    (show |a| < |a|+1 by linarith))).and
      ((ht.eventually (eventually_ge_atTop (|a|+1))).and (eventually_ge_atTop 0))).exists
  change |c k*n| < |a|+1 at h₁
  rw [abs_mul,abs_of_nonneg h₃] at h₁
  exact h₁.not_ge h₂

theorem extend_poly (D : Kit x L) (hd : tangent x L A U c)
    {a b e : ℝ} (hz : ∀ k ∈ labelWindow (whenAt x L) D.W D.start,
      c k = a+b*whenAt x L k+e*(whenAt x L k)^2) :
    ∀ k, c k = a+b*whenAt x L k+e*(whenAt x L k)^2 :=
  fun k => sub_eq_zero.mp (D.extend_zero (hd.residual D.edge_eq a b e)
    (fun i hi => sub_eq_zero.mpr (hz i hi)) k)

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
