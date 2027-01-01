/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MPChange
public import Mixed31.Phases.MPWords
public import Mixed31.Boundary.MNCharges

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Each independent basis obeys the same one-sided loss estimate.
Averaging takes place after these uniform bounds. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {ι : Type*} {v : ι → Fin r → ℂ} {τ γ : ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

namespace PhaseFrame

variable (h : PhaseFrame B K u q v A C L e)

include h in
theorem single_deficit (hT : Cover K u ρ D c m (digits H u m)) (hu : u≠0)
    (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R)
    (hm : 0<m) (n : Grid (d+1)) (i : ι) :
    (∑ x∈A, max ((m:ℝ)*(r*σ)-score hT.S u m q (v i) A (n-corner m n) x) 0) ≤
      charge d H C L r D R σ*((A.card:ℝ)+(m:ℝ)^2*e) := by
  have hv (j : Fin r) := gain_deficit hT
    (mul_ne_zero (mono_nonzero hu h.independent _) ((h.vectors i).ne_zero j))
    hs hR hr (h.shifts hm n i j H)
  have he : (m:ℝ)*(r*σ)=∑ _j : Fin r, (m:ℝ)*σ := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [he,score,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => positive_sum _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => hv j).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact charge_loss d H C L r D e m A hR hs


include h in
theorem local_deficit [Fintype ι] [Nonempty ι]
    (hT : Cover K u ρ D c m (digits H u m)) (hu : u≠0)
    (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R)
    (hm : 0<m) (n : Grid (d+1)) :
    (∑ x∈A, max ((m:ℝ)*(r*σ)-averageScore hT.S u m q v A (n-corner m n) x) 0) ≤
      charge d H C L r D R σ*((A.card:ℝ)+(m:ℝ)^2*e) :=
  mean.deficit (fun i x => score hT.S u m q (v i) A (n-corner m n) x)
    (h.single_deficit hT hu hs hR hr hm n)

end PhaseFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
