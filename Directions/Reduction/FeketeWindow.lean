module

public import Directions.Reduction.FeketeOvershoot

/-!
# Pointwise exponential windows for the perturbed Hankel determinant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}


variable {D E M : ℝ} {k : ℕ}

def Allowed (n k : ℕ) (E : ℝ) (Z : Matrix (Fin l) (Fin l) ℂ) :=
  Z.rank≤k ∧ Entries Z (Real.exp ((n:ℝ)*E))

def Reaches (n l k : ℕ) (E : ℝ) (v : ℂ) (w : ℂ → ℂ) (A : Finset ℂ) (M : ℝ) :=
  ∃ Z : Matrix (Fin l) (Fin l) ℂ, Allowed n k E Z ∧
    Real.exp ((n:ℝ)^2*M) ≤ ‖(hankelOn A v w l + Z).det‖

def Ceiling (n l k : ℕ) (E : ℝ) (v : ℂ) (w : ℂ → ℂ) (A : Finset ℂ) (M : ℝ) :=
  ∀ Z : Matrix (Fin l) (Fin l) ℂ, Allowed n k E Z →
    ‖(hankelOn A v w l + Z).det‖ ≤ Real.exp ((n:ℝ)^2*M)

theorem reaches (hn : 3≤n) (ha : A.card≤n) (h : Chosen v w A S) (hl : S.card=l)
    (hc : Control n v w S D) (hk : 2*cost n v w A S≤k) (he : 4+6*D≤E)
    (hm : M ≤ Real.log (score v w S) / (n:ℝ)^2 - Real.log 2 / (n:ℝ)^2) :
    Reaches n l k E v w A M := by
  have hp := score_pos h.nonreal (fun x hx => h.nonzero x (h.sub hx))
  obtain ⟨Z,hz,hb,hu⟩ := lift_cost hn ha h hl hc
  refine ⟨Z,⟨hz.trans hk,fun i j => (hb i j).trans ?_⟩,le_trans ?_ hu⟩
  · exact (scale_room (by omega) hc.base).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (by positivity)))
  · rw [←Real.le_log_iff_exp_le (by positivity),Real.log_div hp.ne' (by norm_num),mul_comm]
    rw [←sub_div] at hm
    exact (le_div_iff₀ (by positivity)).mp hm

theorem ceiling_of_score (hn : 2≤n) (ha : A.card≤n) (h : Chosen v w A S)
    (hl : S.card=l) (hc : Control n v w S D) (he : 0≤E)
    (hm : Real.log (score v w S) / (n:ℝ)^2 + overhead n k D E ≤ M) :
    Ceiling n l k E v w A M := by
  have hp := score_pos h.nonreal (fun x hx => h.nonzero x (h.sub hx))
  intro Z hz
  apply (lift_upper ha h hl hc hz.1 (by positivity) hz.2).trans
  have ht : (A \ S).card ≤ n := (card_le_card sdiff_subset).trans ha
  have hl' : l≤n := hl ▸ (card_le_card h.sub).trans ha
  apply (mul_le_mul_of_nonneg_left (loss_bound hn hl' ht hc.base he) hp.le).trans
  rw [←Real.exp_log hp,←Real.exp_add,Real.exp_le_exp]
  rw [←le_sub_iff_add_le] at hm
  linarith only [(div_le_iff₀ (by positivity)).mp hm]

end Fekete

end Directions
