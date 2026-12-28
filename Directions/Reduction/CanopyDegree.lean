module

public import Directions.Reduction.CanopyScale

/-!
# A finite degree comparison allowing rank perturbations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}
open Bearing Wiring
variable {P : Finset ℂ} {n l k m : ℕ} {L H t : ℝ}

def penalty (v : ℂ) (t : ℝ) : ℝ := 2*Real.log (max 1 (‖v-I‖/t))

theorem penalty_nonneg (v : ℂ) (t : ℝ) : 0≤penalty v t :=
  mul_nonneg (by norm_num) (Real.log_nonneg (le_max_left ..))

theorem degree_number (hβ : 0<β) (hl : (l:ℝ)≤β*n)
    (hm : 2*(m:ℝ)+3≤(3+β)*n) :
    ((l*(l-1)+l*(2*m+3-3*n):ℕ):ℝ) ≤ 2*(n:ℝ)^2*β^2 := by
  have he : ((2*m+3-3*n:ℕ):ℝ) ≤ β*n := by
    rcases le_total (3*n) (2*m+3) with ht|ht
    · rw [Nat.cast_sub ht]
      push_cast
      linarith
    rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero]
    positivity
  have hl' : ((l-1:ℕ):ℝ)≤β*n := (Nat.cast_le.mpr (Nat.sub_le l 1)).trans hl
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  refine (add_le_add (mul_le_mul hl hl' (by positivity) (by positivity))
    (mul_le_mul hl he (by positivity) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem finite_compare (hg : Regular P) (hn : 0<P.card)
    (hv : v.im≠0) (ht : 0<t) (hti : t<1) (hβ : 0<β)
    (hl : (l:ℝ)≤β*P.card)
    (hm : 2*((lines P).card:ℝ)+3≤(3+β)*P.card)
    (hw : Reaches P.card l k E v (cubic P v) P (β*L))
    (hc : ∀ w : ℂ, ‖w-I‖≤t → Ceiling P.card l k E w (cubic P w) P (β*H)) :
    L ≤ H+β*penalty v t := by
  obtain ⟨Z,hZ,hr⟩ := hw
  rw [cubic_matrix hg] at hr
  have hh : t < |I.im| := by simpa
  have hu : ∀ w : ℂ, ‖w-I‖≤t →
      ‖(Lancet.matrixAt P l (fun _ _ => constant P ^ 2) w + Z).det‖ ≤
        Real.exp ((P.card:ℝ)^2*(β*H)) := by
    intro w hw'
    rw [← cubic_matrix hg]
    exact hc w hw' Z hZ
  have ht' := hr.trans (jamison_cubic_disk hg hn _ Z ht hh hv hu)
  let q := max 1 (‖v-I‖/t)
  have hq : 1≤q := le_max_left ..
  let d := l*(l-1)+l*(2*(lines P).card+3-3*P.card)
  have he : (P.card:ℝ)^2*(β*L) ≤ (P.card:ℝ)^2*(β*H) + (d:ℝ) * Real.log q := by
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_natCast_mul,Real.exp_log (one_pos.trans_le hq)]
    exact ht'
  have hd : (d:ℝ) * Real.log q ≤ 2*(P.card:ℝ)^2*β^2 * Real.log q :=
    mul_le_mul_of_nonneg_right (degree_number hβ hl hm) (Real.log_nonneg hq)
  apply le_of_mul_le_mul_left _ (show 0 < (P.card:ℝ)^2*β by positivity)
  change (P.card:ℝ)^2*β*L ≤ (P.card:ℝ)^2*β*(H+β*(2*Real.log q))
  linarith only [he,hd]

end Canopy

end Directions
