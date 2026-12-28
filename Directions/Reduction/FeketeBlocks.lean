module

public import Directions.Reduction.FeketeScreen

/-!
# A finite bound on the anchor matrix and its inverse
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


variable {D : ℝ}

structure Control (n : ℕ) (v : ℂ) (w : ℂ → ℂ) (S : Finset ℂ) (D : ℝ) : Prop where
  base : 1 ≤ D
  proj : ∀ x∈S, 1 + ‖project v x‖ ≤ D
  upper : ∀ x∈S, ‖w x‖ ≤ D^n
  lower : ∀ x∈S, ‖w x‖⁻¹ ≤ D^n
  inverse : ∀ x∈S, ‖jac S v x‖⁻¹ ≤ D^n

theorem Control.fwd (h : Control n v w S D) (F : Fin l ≃ S) (hl : l≤n) :
    Entries (anchor (project v ∘ node F) (w ∘ node F)) ((D^n)^3) := by
  intro i j
  have hd : 0 ≤ D := zero_le_one.trans h.base
  have ht : 1≤D^n := one_le_pow₀ h.base
  have hv : ‖project v (node F j)‖ ≤ D := by linarith only [h.proj _ (node_mem j (E:=F))]
  have hp := (pow_le_pow_left₀ (norm_nonneg _) hv i.val).trans
    (pow_le_pow_right₀ h.base (i.isLt.le.trans hl))
  have ha : ‖amplify (w ∘ node F) j‖ ≤ D^n := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [amp_mod]
    exact (h.upper _ (node_mem j)).trans (le_self_pow₀ ht (by decide))
  change ‖project v (node F j) ^ i.val * amplify (w ∘ node F) j‖ ≤ _
  rw [norm_mul,norm_pow]
  apply (mul_le_mul hp ha (norm_nonneg _) (by positivity)).trans
  rw [←sq]
  exact pow_le_pow_right₀ ht (by decide)

theorem Control.rev (h : Control n v w S D) (hc : Chosen v w A S)
    (F : Fin l ≃ S) (hl : l≤n) :
    Entries (anchor (project v ∘ node F) (w ∘ node F))⁻¹ ((D^n)^3) := by
  intro i j
  have hd : 0 ≤ D := zero_le_one.trans h.base
  have ht : 1≤D^n := one_le_pow₀ h.base
  have hz := (Plex.injective hc.nonreal).comp (node_inj (E:=F))
  have hw (i) : (w ∘ node F) i≠0 := hc.nonzero _ (hc.sub (node_mem _))
  apply (inverse_bound hz (amp_good hw) i j).trans
  have ha : ‖amplify (w ∘ node F) i‖⁻¹ ≤ D^n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow,amp_mod]
    exact (h.lower _ (node_mem i)).trans (le_self_pow₀ ht (by decide))
  have hp : (∏ j ∈ univ.erase i, (1 + ‖(project v ∘ node F) j‖)) ≤ D^n := by
    apply (prod_le_prod₀ (fun _ _ => by positivity)
      (g:=fun _ => D) (fun j _ => h.proj _ (node_mem j (E:=F)))).trans
    rw [prod_const]
    apply pow_le_pow_right₀ h.base
    exact card_erase_le.trans (by simpa using hl)
  have hj : (∏ j∈univ.erase i, ‖(project v ∘ node F) i - (project v ∘ node F) j‖)⁻¹ ≤ D^n := by
    have he := h.inverse (node F i) (node_mem i)
    rw [jac_mod,← prod_others F i] at he
    exact he
  rw [div_eq_mul_inv,div_eq_mul_inv,show (D^n)^3 = D^n * D^n * D^n by ring]
  exact mul_le_mul (mul_le_mul hp hj (by positivity) (by positivity)) ha
    (by positivity) (by positivity)

end Fekete

end Directions
