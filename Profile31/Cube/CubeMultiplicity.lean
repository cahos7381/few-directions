/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Cube.CubeSurvive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! A collision bound on the sums limits the size of every cloud. -/

open Real

variable {ι : Type} {A : Finset ℂ} {e : ℕ}

variable [Fintype ι] {v : ι → ℂ}

def Few (v : ι → ℂ) : Prop :=
  ∀ x : ℂ, ((univ.filter fun b => word v b=x).card)^2 ≤ 2^Fintype.card ι

theorem cloud_sq (ha : A.Nonempty) (hf : Few v) (z : ℂ) :
    (cloud A v z).card^2 ≤ A.card^2 * 2^Fintype.card ι := by
  let W := fun x => univ.filter (fun b => word v b=z-x)
  obtain ⟨y,_,hy⟩ := exists_max_image A (fun x => (W x).card) ha
  have hh : cloud A v z ⊆ A.biUnion W := by
    intro b hb
    exact mem_biUnion.mpr ⟨_,(in_cloud _ _ _ _).mp hb,
      mem_filter.mpr ⟨mem_univ _,(sub_sub_cancel ..).symm⟩⟩
  have hu : (cloud A v z).card ≤ A.card*(W y).card := by
    apply ((card_le_card hh).trans card_biUnion_le).trans
    simpa using sum_le_sum (s:=A) (fun x hx => hy x hx)
  exact (Nat.pow_le_pow_left hu _).trans (by
    rw [mul_pow];exact Nat.mul_le_mul_left _ (hf _))

theorem cloud_edges (ha : A.Nonempty) (hf : Few v) (z : ℂ) :
    (∑ i, ((edges (cloud A v z) i).card:ℝ))*log 2 ≤
      (cloud A v z).card*(log A.card+(Fintype.card ι:ℝ)*log 2/2) := by
  apply (induced univ _).trans
  rcases Nat.eq_zero_or_pos (cloud A v z).card with hh|hh
  · simp [hh]
  have hm : 0<(A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hc : ((cloud A v z).card:ℝ)^2 ≤ (A.card:ℝ)^2 * 2^Fintype.card ι :=
    by exact_mod_cast cloud_sq ha hf z
  have hu := log_le_log (by positivity) hc
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow] at hu
  push_cast at hu
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)

end Cube

end ComplexGap

end Directions.Critical
