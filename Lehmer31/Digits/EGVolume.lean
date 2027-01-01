/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.EGCat
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

namespace Alphabet
open Complex
variable {L : Type*} [Field L] [Algebra ℚ L] {a b α : L} {K m k : ℕ}

open MeasureTheory Metric

def discs (c : Fin m → ℂ) (t : Fin m → ℝ) (R : ℝ) :=
  Set.univ.pi (fun i => closedBall (c i) (t i*R))

def reference (R : ℝ) := volume.real (closedBall (0:ℂ) R)

theorem reference_pos {R : ℝ} (hR : 0<R) : 0<reference R :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ hR).ne' measure_closedBall_lt_top.ne

theorem volume_discs {R : ℝ} (hR : 0≤R) (c : Fin m → ℂ) {t : Fin m → ℝ}
    (ht : ∀ i, 0≤t i) :
    volume.real (discs c t R) = (∏ i, t i)^2 * reference R ^ m := by
  rw [measureReal_def,discs,volume_pi_pi,ENNReal.toReal_prod]
  have hh (i : Fin m) : (volume (closedBall (c i) (t i*R))).toReal=(t i)^2*reference R := by
    rw [Measure.addHaar_closedBall_mul volume _ (ht i) hR,finrank_real_complex,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  simp only [hh,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow]

theorem cover_volume {ι : Type*} {R : ℝ} (hR : 0<R) {t : Fin m → ℝ}
    (ht : ∀ i, 0≤t i) (S : Finset ι) (c : ι → Fin m → ℂ)
    (hc : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖≤t i*R) →
      ∃ a∈S, ∀ i, ‖z i-c a i‖≤R) :
    (∏ i, t i)^2 ≤ (S.card:ℝ) := by
  let V := fun a => discs (c a) (fun _ => 1) R
  have hs : discs 0 t R ⊆ ⋃ a∈S, V a := by
    intro z hz
    have hu (i : Fin m) : ‖z i‖≤t i*R := by
      simpa only [mem_closedBall,Pi.zero_apply,dist_zero_right] using
        (Set.mem_pi.mp hz) i (Set.mem_univ i)
    obtain ⟨a,ha,hh⟩ := hc z hu
    refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,?_⟩⟩
    exact Set.mem_pi.mpr fun i _ => by simpa only [mem_closedBall,one_mul,dist_eq_norm] using hh i
  have hv : ∀ a, volume (V a)<⊤ := by
    intro a
    unfold V discs
    rw [volume_pi_pi]
    apply ENNReal.prod_lt_top
    exact fun _ _ => measure_closedBall_lt_top
  have hf : volume (⋃ a∈S, V a)<⊤ :=
    measure_biUnion_lt_top S.finite_toSet (fun i _ => hv i)
  have hu := (measureReal_mono hs hf.ne).trans (measureReal_biUnion_finset_le S V)
  have he (a : ι) : volume.real (V a) = reference R ^ m := by
    simpa [V] using volume_discs hR.le (c a) (t:=fun _ => 1) (fun _ => zero_le_one)
  simp only [volume_discs hR.le _ ht,he,sum_const,nsmul_eq_mul] at hu
  exact le_of_mul_le_mul_right hu (pow_pos (reference_pos hR) _)

end Alphabet

end MeasureGrowth


end Directions.Critical
