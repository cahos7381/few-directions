module

public import Directions.Reduction.BladeQuadratic

/-!
# Weights and their coherent divisors on the arrangement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blade

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b : ℂ} {t c d u v : ℝ} {n m k : ℕ}
  {W : ℂ → ℝ[X]}


variable {H U : ℂ → ℝ[X]}

theorem weights (hp : Regular P) : Signed P (Jet.weight P) := by
  constructor
  · constructor
    intro x hx y hy h
    exact opposite hp hx hy h rfl
  intro x hx y hy h he
  exact (mem_sdiff.mp ((weight_root hp hx _).mp he)).2 (ray_mem hy h)

theorem divide (hw : Signed P W) (hc : coherent P H)
    (hf : ∀ x ∈ P, W x = H x * U x) : Signed P U := by
  have hh (x) (hx : x ∈ P) (y) (hy : y ∈ P) (he : x ≠ y) :
      (H x).eval (slope x y) * (U x).eval (slope x y) ≠ 0 := by
    rw [← eval_mul,← hf x hx]
    exact hw.nz x hx y hy he
  constructor
  · constructor
    intro x hx y hy he
    have hm := hw.node x hx y hy he
    rw [hf x hx,hf y hy,eval_mul,eval_mul,← hc x hx y hy he,← mul_neg] at hm
    exact mul_left_cancel₀ (left_ne_zero_of_mul (hh x hx y hy he)) hm
  exact fun x hx y hy he => right_ne_zero_of_mul (hh x hx y hy he)

theorem constant_obstruction (hw : Signed P W)
    (hd : ∀ x ∈ P, (W x).natDegree ≤ 0) (hn : 3 ≤ P.card) : False := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have hthr : ¬ P ⊆ {a,b} := by
    intro h
    have := card_le_card h
    rw [card_pair hne] at this
    omega
  obtain ⟨p,hp',hn'⟩ := not_subset.mp hthr
  simp only [mem_insert,mem_singleton,not_or] at hn'
  have h (x) (hx : x ∈ P) (t : ℝ) : (W x).eval t = (W x).coeff 0 := by
    exact (congrArg (Polynomial.eval t)
      (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd x hx)))).trans (eval_C ..)
  have ha' := hw.node _ hp' _ ha hn'.1
  have hb' := hw.node _ hp' _ hb hn'.2
  have hc := hw.node _ ha _ hb hne
  have he := hw.nz _ ha _ hb hne
  simp only [h _ ha,h _ hb,h _ hp'] at ha' hb' hc he
  exact he (by linarith)

theorem linear_residue (hp : Regular P) (hc : coherent P H)
    (hf : ∀ x ∈ P, Jet.weight P x = H x * U x)
    (hd : LinearRows P U) (hn : 3 ≤ P.card) : OnConic P :=
  linear_conic hp (divide (weights hp) hc hf) hd hn

theorem smallest (hp : Regular P) (hn : 3 ≤ P.card)
    (hm : (lines P).card ≤ P.card) : OnConic P := by
  apply linear_conic hp (weights hp) _ hn
  intro x hx
  rw [weight_degree hp hx,deficit,Turn.slope_count hp]
  omega

theorem equal (hg : General P) (hn : 5 ≤ P.card)
    (hm : (lines P).card ≤ P.card) : fits P := by
  obtain ⟨L,hl⟩ := shear_separates P
  have hp : Regular (P.image L) := ⟨hg.image_affine L,hl⟩
  exact Branch.conic hg hn (OnConic.pull (smallest hp
    (by rw [card_image_of_injective _ L.injective];omega)
    (by rwa [card_image_of_injective _ L.injective,card_lines_affine]))) (by omega)

end Blade

end Directions
