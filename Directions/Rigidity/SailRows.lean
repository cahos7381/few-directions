module

public import Directions.Rigidity.SailWeights

/-!
# A factorial-free row estimate for perturbed Hankel determinants
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}

open Fekete Bearing Canopy Wiring
variable {n m k : ℕ} {u : ℂ → ℂ}

theorem power (hx : ‖x‖≤K) (hm : m≤n) :
    ‖x‖^m ≤ Real.exp (n*K) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (hx.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp K))) m).trans
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hm) ((norm_nonneg _).trans hx))

theorem row_term (hx : ‖x‖≤K) (i j : Fin m) (hm : m≤n)
    (hz : ‖z‖≤Real.exp (n*M)) :
    ‖z*x^(i.val+j.val)‖ ≤ Real.exp (n*(M+2*K)) := by
  rw [norm_mul,norm_pow,pow_add]
  have hi := power hx (le_trans i.isLt.le hm)
  have hj := power hx (le_trans j.isLt.le hm)
  apply (mul_le_mul hz (mul_le_mul hi hj (by positivity) (by positivity))
    (by positivity) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 1;ring)

theorem entries (hv : ∀ x∈A, ‖project v x‖≤K) (ha : A.card≤n) (hm : m≤n)
    (hw : ∀ x∈A, ‖u x‖≤Real.exp (n*M)) (he : 0≤E) (hk : 0≤K) (hM : 0≤M)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hz : Allowed n k E Z) :
    MaxVol.Entries (hankelOn A v u m + Z) (Real.exp (n*(1+M+2*K+E))) := by
  intro i j
  let d := M+2*K+E
  have ha' : ((A.card:ℝ)+1) ≤ Real.exp n :=
    (add_le_add (by exact_mod_cast ha) le_rfl).trans (Real.add_one_le_exp _)
  have ht : ‖hankelOn A v u m i j‖ ≤ A.card * Real.exp (n*d) := by
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    exact (row_term (hv x hx) i j hm (hw x hx)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he)
        (by positivity)))
  have ht' : ‖Z i j‖ ≤ Real.exp (n*d) := (hz.2 i j).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity)))
  rw [Matrix.add_apply]
  apply (norm_add_le _ _).trans
  apply (add_le_add ht ht').trans
  rw [← add_one_mul]
  apply (mul_le_mul_of_nonneg_right ha' (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact le_of_eq (by dsimp [d];congr 1;ring)

theorem rows_det {Z : Matrix (Fin m) (Fin m) ℂ} (hm : m≤n) (hM : 0≤M)
    (hz : MaxVol.Entries Z (Real.exp (n*M))) :
    ‖Z.det‖ ≤ Real.exp ((n:ℝ)^2*(1+M)) := by
  have hr : MaxVol.Rows Z (Real.exp ((n:ℝ)*(1+M))) := by
    intro i
    have ha : (Fintype.card (Fin m):ℝ) ≤ Real.exp n := by
      rw [Fintype.card_fin]
      apply (show (m:ℝ)≤n by exact_mod_cast hm).trans
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    apply (MaxVol.row_bound hz i).trans
    apply (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1;ring)
  apply (MaxVol.bound_rows _).trans
  apply (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (fun i _ => hr i)).trans
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

theorem finite_bound (hv : ∀ x∈A, ‖project v x‖≤K) (ha : A.card≤n) (hm : m≤n)
    (hw : ∀ x∈A, ‖u x‖≤Real.exp (n*(M*light v))) (he : 0≤E) (hk : 0≤K) (hM : 0≤M)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hz : Allowed n k E Z) :
    ‖(hankelOn A v u m + Z).det‖ ≤ Real.exp ((n:ℝ)^2*((2+M+2*K+E)*light v)) := by
  have ht := light_pos v
  have hu := entries hv ha hm hw he hk (mul_nonneg hM ht.le) hz
  apply (rows_det hm (by positivity) hu).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (light_one v) (show 0≤2+2*K+E by positivity)]

end Sail

end Directions
