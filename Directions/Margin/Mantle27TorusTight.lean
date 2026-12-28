module

public import Directions.Margin.Mantle27TorusAxes

/-!
# Sharper sign bounds on the rectangle and diamond
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {a b c d e f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

theorem rectangle_signs {F : Fibre}
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0)
    (heq : ∀ x y, F.Holds x y ↔ (a*x^2+b*x+c)*(d*y^2+e*y+f) = D*x*y)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (he : ∀ p ∈ S, F.Holds p.1 p.2) :
    (signSet F S (-1) 1).card ≤ 4 ∧ (signSet F S 1 (-1)).card ≤ 4 := by
  constructor
  · apply one_axis_card ha hc hd hf hD hne
      (fun p hp => hx p (mem_filter.mp hp).1)
      (fun p hp => hy p (mem_filter.mp hp).1)
      (fun p hp => (heq _ _).mp (he p (mem_filter.mp hp).1))
    intro p hp
    exact (heq _ _).mp (by simpa using (mem_filter.mp hp).2)
  apply second_axis_card ha hc hd hf hD hne
    (fun p hp => hx p (mem_filter.mp hp).1)
    (fun p hp => hy p (mem_filter.mp hp).1)
    (fun p hp => (heq _ _).mp (he p (mem_filter.mp hp).1))
  intro p hp
  exact (heq _ _).mp (by simpa using (mem_filter.mp hp).2)

theorem rectangle_80 (hh : 0 < h)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0) (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 80 := by
  obtain ⟨A,_,_,h₀,hr,hprice,heq⟩ := rectangle_data ha hc hd hf hD hne
  have he : ∀ p ∈ S, A.F.Holds p.1 p.2 := fun p hp => (heq _ _).mpr (hPQ p hp)
  by_cases hn : A.F.Splits
  · exact (Fibre.split_bound hh hArc he hn).trans (by decide)
  obtain ⟨h₁,h₂⟩ := rectangle_signs ha hc hd hf hD hne heq
    (fun p hp => unit_ne (hArc.left p hp)) (fun p hp => unit_ne (hArc.right p hp)) he
  have h₃ := Frame.sign_set_card h₀ hr hn he hArc
    (s:=-1) (t:=-1) (.inr rfl) (.inr rfl) (by norm_num)
  have h₄ := sum_signs (n:=8*A.price) h₁ h₂ h₃
    (fun _ hs => Frame.free_card hh h₀ hn (fun p hp => he p (hs hp)) (hArc.sub hs))
  omega

/-- A diamond of area two. Coordinates need not be individually injective. -/
theorem diamond_40 (hh : 0 < h)
    (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+c)*p.2+(d*p.2^2+f)*p.1 = D*p.1*p.2) :
    S.card ≤ 40 := by
  let J := C (-a)*X^2+C D*X+C (-c)
  have hj : J ≠ 0 := by
    intro hz
    have h₁ := congrArg (eval 0) hz
    simp [J,hc] at h₁
  have hcop : IsCoprime X J := cop_X (neg_ne_zero.mpr hc)
  have hdeg : J.natDegree ≤ 2 := natDegree_quadratic_le
  have hcoef : J.coeff 1 ≠ 0 := by simp [J,coeff_C_mul,hD]
  let F : Fibre := ⟨d,f,X,J,hd,hf,X_ne_zero,hj,hcop,
    by simp,by simp,hdeg,.inr ⟨rfl,hcoef⟩⟩
  let A : Frame := ⟨F,1,1,by simp [F]⟩
  have hp0 : A.R.eval 0 ≠ 0 := by simp [A]
  have hr : A.Rigid := by
    intro s t hs ht hg
    obtain ⟨_,h₂⟩ := Frame.sign_eval hp0 hs ht hg
    change ∀ x, t*J.eval (s*x) = s^1*J.eval x at h₂
    have hts : t = s := by
      have h := h₂ 0
      simp [J] at h
      exact h.resolve_right hc
    subst t
    have hs' : s = 1 := by
      have h := h₂ 1
      rw [pow_one,mul_one] at h
      have h' := mul_left_cancel₀ hs.ne h
      simp only [J,eval_add,eval_mul,eval_X,eval_pow,eval_C,Frame.sq_sign hs,one_pow] at h'
      apply mul_left_cancel₀ hD
      linear_combination h'
    exact ⟨hs',hs'⟩
  have hprice : A.price = 4 := by simp [Frame.price,A]
  have hev : ∀ p ∈ S, A.F.Holds p.1 p.2 := by
    intro p hp
    simp only [A,F,Fibre.Holds,J,eval_mul,eval_add,eval_X,eval_C,eval_pow]
    linear_combination hPQ p hp
  by_cases hn : A.F.Splits
  · exact (Fibre.split_bound hh hArc hev hn).trans (by decide)
  have h₁ := Frame.sign_set_card hp0 hr hn hev hArc
    (s:=-1) (t:=1) (.inr rfl) (.inl rfl) (by norm_num)
  have h₂ := Frame.sign_set_card hp0 hr hn hev hArc
    (s:=1) (t:=-1) (.inl rfl) (.inr rfl) (by norm_num)
  have h₃ : (signSet A.F S (-1) (-1)).card ≤ 0 := by
    suffices signSet A.F S (-1) (-1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hbad := mul_ne_zero (mul_ne_zero hD (unit_ne (hArc.left p hp)))
      (unit_ne (hArc.right p hp))
    apply hbad
    simp only [A,F,Fibre.Holds,J,eval_mul,eval_add,eval_X,eval_C,eval_pow] at he
    linear_combination -he/2 - (hPQ p hp)/2
  have h₄ := sum_signs (n:=8*A.price) h₁ h₂ h₃
    (fun _ hs => Frame.free_card hh hp0 hn (fun p hp => hev p (hs hp)) (hArc.sub hs))
  omega

end Directions.Biquad
