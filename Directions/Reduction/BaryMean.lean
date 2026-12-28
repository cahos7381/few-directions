module

public import Directions.Reduction.BarySurvival

/-!
# Common endpoint sum of every minimally occupied direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem order (hp : Regular P) (hr : Index P r) (ht : t ∈ slopeSet P) :
    r+1 ≤ (activeSet P t).card := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := pair_at hp ht
  have h := removed hp rfl hx hy hne he
  have hl := card_pos.mpr (show (activeSet P t).Nonempty from ⟨x,hx⟩)
  by_contra! hn
  rw [below hp hr (by rw [card_erase_of_mem hx];omega),map_zero,eval_zero] at h
  exact h rfl

theorem minimal (hp : Regular P) (hr : Index P r) (ht : t ∈ slopeSet P)
    (hm : (activeSet P t).card = r+1) :
    moment P 3 r ≠ 0 ∧ moment P 3 (r+1) = total (activeSet P t) * moment P 3 r := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := pair_at hp ht
  have h := removed hp rfl hx hy hne he
  rw [first hp hr (by rw [card_erase_of_mem hx,hm];omega)] at h
  constructor
  · intro he'
    rw [he',map_zero,eval_zero] at h
    exact h rfl
  have hl := contact (j:=0) hp hr ht (Subset.refl _) (by omega)
  rw [second hp hr (by omega)] at hl
  exact sub_eq_zero.mp hl

theorem total_eval (t : ℝ) (S : Finset ℂ) :
    (total S).eval t = (∑ x ∈ S, x).re*t-(∑ x ∈ S, x).im := by
  simp only [total,eval_finsetSum,projection,re_sum,im_sum,Finset.sum_mul,sum_sub_distrib]

theorem total_inj (ht : total S = total T) :
    ∑ x ∈ S, x = ∑ x ∈ T, x := by
  have hz := congrArg (Polynomial.eval 0) ht
  have ho := congrArg (Polynomial.eval 1) ht
  simp only [total_eval,mul_zero,mul_one] at hz ho
  exact Complex.ext (by linarith only [hz,ho]) (by linarith only [hz])

theorem common (hp : Regular P) (hr : Index P r) (ht : t ∈ slopeSet P)
    (hu : u ∈ slopeSet P) (hm : (activeSet P t).card = r+1)
    (hn : (activeSet P u).card = r+1) :
    ∑ x ∈ activeSet P t, x = ∑ x ∈ activeSet P u, x := by
  obtain ⟨h,h₁⟩ := minimal hp hr ht hm
  have h₂ := (minimal hp hr hu hn).2
  exact total_inj (mul_right_cancel₀ h (h₁.symm.trans h₂))

end Bary

end Directions
