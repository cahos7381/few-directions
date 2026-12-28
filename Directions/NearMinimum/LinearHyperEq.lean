module

public import Directions.Occupancy.DoubleFan
public import Directions.Occupancy.Hyperbola
public import Directions.Occupancy.Coordinates

/-!
# A resultant for common hyperbolic directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound.HyperEq

open Polynomial Grid

variable {p q : ℂ} {t s r u v : ℝ}

def A (p q : ℂ) (u v : ℝ) : ℝ[X] :=
  C (p.im*u*v^2)*X - C (q.im*u^2*v)

def B (p q : ℂ) (u v : ℝ) : ℝ[X] :=
  C (u^2) - C (v^2)*X^2 + C (u*v*(p.re*q.im-q.re*p.im))*X

def D (p q : ℂ) (u v : ℝ) : ℝ[X] := C (q.re*v)*X - C (p.re*u)

def res (p q : ℂ) (u v : ℝ) : ℝ[X] :=
  X * (A p q 1 1 * D p q u v - A p q u v * D p q 1 1)^2 -
    (A p q 1 1 * B p q u v - A p q u v * B p q 1 1) *
    (B p q 1 1 * D p q u v - B p q u v * D p q 1 1)

theorem res_degree (p q : ℂ) (u v : ℝ) : (res p q u v).natDegree ≤ 6 := by
  unfold res A B D
  compute_degree

theorem res_ne (hp : p.re ≠ 0) (hq : q.im ≠ 0) (hu : u ≠ 0) (hu1 : u ≠ 1) (hv : v ≠ 1) :
    res p q u v ≠ 0 := by
  have h : eval 0 (res p q u v) =
      -(q.im * u^2 * (v-1)) * (p.re*u*(u-1)) := by
    simp [res,A,B,D]
    ring
  intro he
  rw [he,eval_zero] at h
  exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero hq (pow_ne_zero _ hu)) (sub_ne_zero.mpr hv)))
    (mul_ne_zero (mul_ne_zero hp hu) (sub_ne_zero.mpr hu1))) h.symm

theorem eliminate {a b d a' b' d' : ℝ}
    (h : r*a*t^2+b*t+d = 0) (h' : r*a'*t^2+b'*t+d' = 0) :
    r*(a*d'-a'*d)^2 - (a*b'-a'*b)*(b*d'-b'*d) = 0 := by
  have h₁ : a*d'-a'*d = -(a*b'-a'*b)*t := by linear_combination a*h' - a'*h
  have h₂ : b*d'-b'*d = r*(a*b'-a'*b)*t^2 := by linear_combination b*h' - b'*h
  rw [h₁,h₂]
  ring

def Eqn (p q : ℂ) (u v r t : ℝ) : Prop :=
  r * eval r (A p q u v) * t^2 + eval r (B p q u v) * t + eval r (D p q u v) = 0

def Parallel (p q : ℂ) (t s : ℝ) : Prop :=
  t*(t-p.re)*(1-s*q.im) = s*(s-q.re)*(1-t*p.im)

theorem parallel {x y : ℂ} (hp : ¬Hyp p) (hq : ¬Hyp q) (hx : Hyp x) (hy : Hyp y)
    (he : fan p x = fan q y) : Parallel p q x.re y.re := by
  have hd := (code_eq_iff_det (sub_ne_zero.mpr (show x ≠ p from fun e => hp (e ▸ hx)))
    (sub_ne_zero.mpr (show y ≠ q from fun e => hq (e ▸ hy)))).mp he
  simp only [det,sub_re,sub_im] at hd
  unfold Parallel
  unfold Hyp at hx hy
  linear_combination x.re*y.re*hd - x.re*(x.re-p.re)*hy + y.re*(y.re-q.re)*hx

theorem fan_eqn (ht : t ≠ 0) (he : Parallel p q (u*t) (v*s)) (hr : s = r*t) :
    Eqn p q u v r t := by
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  simp only [A,B,D,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  unfold Parallel at he
  rw [hr] at he
  linear_combination he

theorem res_root (h : Eqn p q 1 1 r t) (h' : Eqn p q u v r t) :
    eval r (res p q u v) = 0 := by
  simp only [res,eval_sub,eval_pow,eval_mul,eval_X]
  exact eliminate h h'

theorem not_identical (hq : ¬Hyp q) (hneq : p ≠ q) (hne : p ≠ -q) (hr : r ≠ 0)
    (ha : r*eval r (A p q 1 1) = 0) (hb : eval r (B p q 1 1) = 0)
    (hd : eval r (D p q 1 1) = 0) : False := by
  replace ha := (mul_eq_zero.mp ha).resolve_left hr
  simp [A] at ha
  simp [D] at hd
  simp [B] at hb
  have hp : p.re = q.re*r := (sub_eq_zero.mp hd).symm
  have hi : p.im*r = q.im := sub_eq_zero.mp ha
  have he : r^2 = 1 := by
    apply mul_left_cancel₀ (show q.re*q.im - 1 ≠ 0 from sub_ne_zero.mpr hq)
    rw [hp] at hb
    linear_combination hb + q.re*hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show r^2 = (1 : ℝ)^2 by rwa [one_pow]) with he | he
  · rw [he,mul_one] at hp hi
    exact hneq (Complex.ext hp hi)
  rw [he,mul_neg_one] at hp hi
  exact hne (Complex.ext (by simpa) (by rw [neg_im];linarith))

/-- A convenient ordering of the two observers. The two axis cases have a
linear equation in place of the quadratic. -/
def Ordered (p q : ℂ) : Prop :=
  p.re ≠ 0 ∧ q.im ≠ 0 ∨
  p.re ≠ 0 ∧ p.im = 0 ∧ q.im = 0 ∨
  q.im ≠ 0 ∧ p.re = 0 ∧ q.re = 0

theorem order (hp : p ≠ 0) (hq : q ≠ 0) : Ordered p q ∨ Ordered q p := by
  have h₁ : p.re ≠ 0 ∨ p.im ≠ 0 := by
    by_contra! h
    exact hp (Complex.ext h.1 h.2)
  have h₂ : q.re ≠ 0 ∨ q.im ≠ 0 := by
    by_contra! h
    exact hq (Complex.ext h.1 h.2)
  unfold Ordered
  tauto

theorem eliminant (hp : Ordered p q) (hu : u ≠ 0) (hu1 : u ≠ 1) (hv : v ≠ 1) :
    ∃ F : ℝ[X], F ≠ 0 ∧ F.natDegree ≤ 6 ∧ ∀ r t : ℝ, r ≠ 0 → t ≠ 0 →
      Eqn p q 1 1 r t → Eqn p q u v r t → eval r F = 0 := by
  rcases hp with ⟨hp,hq⟩ | ⟨hp,hp',hq'⟩ | ⟨hq,hp',hq'⟩
  · exact ⟨_,res_ne hp hq hu hu1 hv,res_degree ..,fun _ _ _ _ => res_root⟩
  · refine ⟨B p q 1 1*D p q u v - B p q u v*D p q 1 1,?_,by unfold B D; compute_degree; decide,?_⟩
    · intro he
      have hz := congrArg (eval 0) he
      simp [B,D] at hz
      apply mul_ne_zero (mul_ne_zero hp hu) (sub_ne_zero.mpr hu1)
      linear_combination hz
    intro r t _ _ h h'
    simp only [Eqn,A,hp',hq',zero_mul,eval_C,eval_sub,eval_mul,
      eval_X,sub_zero,zero_add,mul_zero] at h h' ⊢
    linear_combination eval r (B p q 1 1) * h' - eval r (B p q u v) * h
  refine ⟨A p q 1 1*B p q u v - A p q u v*B p q 1 1,?_,by unfold A B; compute_degree; decide,?_⟩
  · intro he
    have hz := congrArg (eval 0) he
    simp [A,B] at hz
    apply mul_ne_zero (mul_ne_zero hq (pow_ne_zero 2 hu)) (sub_ne_zero.mpr hv)
    linear_combination hz
  intro r t _ ht h h'
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  simp only [Eqn,D,hp',hq',zero_mul,eval_C,eval_sub,eval_mul,
    eval_X,sub_zero,add_zero] at h h' ⊢
  linear_combination eval r (A p q 1 1) * h' - eval r (A p q u v) * h

theorem few {ι : Type*} {T : Finset ι} {x y : ι → ℝ}
    (hp : Ordered p q) (hq' : ¬Hyp q) (hneq : p ≠ q) (hne : p ≠ -q)
    (hu : u ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hx : ∀ i ∈ T, x i ≠ 0) (hy : ∀ i ∈ T, y i ≠ 0)
    (hi : ∀ i ∈ T, ∀ j ∈ T, x i = x j → y i = y j → i = j)
    (hf : ∀ i ∈ T, Parallel p q (x i) (y i))
    (hg : ∀ i ∈ T, Parallel p q (u*x i) (v*y i)) : T.card ≤ 12 := by
  classical
  let f := fun i => y i / x i
  have hr (i) (h : i ∈ T) : y i = f i * x i := (div_mul_cancel₀ _ (hx i h)).symm
  have he (i) (h : i ∈ T) : Eqn p q 1 1 (f i) (x i) :=
    fan_eqn (hx i h) (by simpa only [one_mul] using hf i h) (hr i h)
  have hl : (T.image f).card ≤ 6 := by
    by_contra! hc
    obtain ⟨F,hF,hd,h⟩ := eliminant hp hu hu1 hv1
    apply hF
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image f) _
      (lt_of_le_of_lt hd hc)
    intro r h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    apply h _ _ (div_ne_zero (hy i hi) (hx i hi)) (hx i hi) (he i hi)
    exact fan_eqn (hx i hi) (hg i hi) (hr i hi)
  refine le_trans (card_le_mul_card_image (f := f) T 2 ?_) (by omega)
  intro r hr'
  by_contra! hc
  obtain ⟨i,hi',j,hj',k,hk',hij,hik,hjk⟩ := two_lt_card.mp hc
  have hij' : ∀ a ∈ T.filter (fun i => f i = r), ∀ b ∈ T.filter (fun i => f i = r),
      a ≠ b → x a ≠ x b := by
    intro a ha b hb hn hab
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact hn (hi a ha b hb hab (by rw [hr a ha,hr b hb,ha',hb',hab]))
  have eqn : ∀ i ∈ T.filter (fun i => f i = r), Eqn p q 1 1 r (x i) := by
    intro i hi
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    exact hri ▸ he i hi
  obtain ⟨ha,hb,hd⟩ := quadratic_vanish (hij' _ hi' _ hj' hij) (hij' _ hi' _ hk' hik)
    (hij' _ hj' _ hk' hjk) (eqn i hi') (eqn j hj') (eqn k hk')
  obtain ⟨hi,hi''⟩ := mem_filter.mp hi'
  exact not_identical hq' hneq hne (by rw [← hi''];exact div_ne_zero (hy _ hi) (hx _ hi)) ha hb hd

end LinearBound.HyperEq

end Directions
