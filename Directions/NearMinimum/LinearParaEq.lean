module

public import Directions.NearMinimum.LinearHyperEq
public import Directions.Occupancy.Parabola

/-!
# The additive resultant for common parabolic directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound.ParaEq

open Polynomial Grid

variable {p q : ℂ} {u v t s r : ℝ}

def A (p q : ℂ) : ℝ[X] := C (p.re-q.re) - X

def B (p q : ℂ) : ℝ[X] := C (q.im-p.im) + C (2*p.re)*X - X^2

def D (p q : ℂ) : ℝ[X] := C (p.im*q.re - q.im*p.re) - C p.im*X + C p.re*X^2

def E (u v : ℝ) : ℝ[X] := C (u-v)

def F (p q : ℂ) (u v : ℝ) : ℝ[X] :=
  C (u^2-v^2+2*(v*p.re-u*q.re)) - C (2*v)*X

def G (p q : ℂ) (u v : ℝ) : ℝ[X] :=
  C ((u^2-p.im)*(v-q.re)+(v^2-q.im)*(p.re-u)-p.im*q.re+q.im*p.re) +
    C (u^2+2*v*(p.re-u))*X - C u*X^2

/-- Eliminate using the difference of the two quadratics to avoid a spurious
degree seven term. The surviving degree six coefficient is −uv. -/
def res (p q : ℂ) (u v : ℝ) : ℝ[X] :=
  (A p q * G p q u v - E u v * D p q)^2 -
  (A p q * F p q u v - E u v * B p q) * (B p q * G p q u v - F p q u v * D p q)

theorem res_degree (p q : ℂ) (u v : ℝ) : (res p q u v).natDegree ≤ 6 := by
  unfold res A B D E F G
  compute_degree

theorem res_ne (hu : u ≠ 0) (hv : v ≠ 0) : res p q u v ≠ 0 := by
  have hc : (res p q u v).coeff 6 = -(u*v) := by
    unfold res A B D E F G
    compute_degree
    all_goals first | decide | ring
  intro he
  rw [he,coeff_zero] at hc
  exact neg_ne_zero.mpr (mul_ne_zero hu hv) hc.symm

def Parallel (p q : ℂ) (t s : ℝ) : Prop :=
  (t^2-p.im)*(s-q.re) = (s^2-q.im)*(t-p.re)

theorem parallel {x y : ℂ} (hp : ¬Par p) (hq : ¬Par q) (hx : Par x) (hy : Par y)
    (he : fan p x = fan q y) : Parallel p q x.re y.re := by
  have hd := (code_eq_iff_det (sub_ne_zero.mpr (show x ≠ p from fun e => hp (e ▸ hx)))
    (sub_ne_zero.mpr (show y ≠ q from fun e => hq (e ▸ hy)))).mp he
  unfold Par at hx hy
  simp only [det,sub_re,sub_im,hx,hy] at hd
  unfold Parallel
  linear_combination -hd

def Eqn (p q : ℂ) (r t : ℝ) : Prop :=
  eval r (A p q)*t^2 + eval r (B p q)*t + eval r (D p q) = 0

theorem fan_eqn (he : Parallel p q t s) (hr : s = t+r) : Eqn p q r t := by
  simp only [Eqn,A,B,D,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  unfold Parallel at he
  rw [hr] at he
  linear_combination he

theorem res_root (h : Eqn p q r t) (he : Parallel p q (t+u) (s+v))
    (hr : s = t+r) : eval r (res p q u v) = 0 := by
  have h' : eval r (E u v)*t^2+eval r (F p q u v)*t+eval r (G p q u v) = 0 := by
    unfold Parallel at he
    rw [hr] at he
    simp only [Eqn,A,B,D,E,F,G,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] at h ⊢
    linear_combination he-h
  simp only [res,eval_sub,eval_pow,eval_mul]
  simpa only [one_mul] using HyperEq.eliminate (r := 1)
    (a := eval r (A p q)) (b := eval r (B p q)) (d := eval r (D p q))
    (a' := eval r (E u v)) (b' := eval r (F p q u v)) (d' := eval r (G p q u v))
    (t := t) (by rw [one_mul];exact h) (by rw [one_mul];exact h')

theorem not_identical (hp : ¬Par p) (hne : p ≠ q)
    (ha : eval r (A p q) = 0) (hb : eval r (B p q) = 0)
    (hd : eval r (D p q) = 0) : False := by
  simp only [A,B,D,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] at ha hb hd
  have hr : r = 0 := by
    apply mul_left_cancel₀ (show 2*(p.re^2-p.im) ≠ 0 from
      mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hp)))
    rw [mul_zero]
    linear_combination p.im*ha + p.re*hb + hd
  rw [hr] at ha hb
  exact hne (Complex.ext (by linarith) (by linarith))

theorem few {ι : Type*} {T : Finset ι} {x y : ι → ℝ}
    (hp : ¬Par p) (hne : p ≠ q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hi : ∀ i ∈ T, ∀ j ∈ T, x i = x j → y i = y j → i = j)
    (hf : ∀ i ∈ T, Parallel p q (x i) (y i))
    (hg : ∀ i ∈ T, Parallel p q (x i+u) (y i+v)) : T.card ≤ 12 := by
  classical
  let f := fun i => y i - x i
  have hr (i) (_h : i ∈ T) : y i = x i + f i := (add_sub_cancel ..).symm
  have he (i) (h : i ∈ T) : Eqn p q (f i) (x i) := fan_eqn (hf i h) (hr i h)
  have hl : (T.image f).card ≤ 6 := by
    by_contra! hc
    apply res_ne (p := p) (q := q) hu hv
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image f) _
      (lt_of_le_of_lt (res_degree ..) hc)
    intro r h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact res_root (he i hi) (hg i hi) (hr i hi)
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
  have eqn : ∀ i ∈ T.filter (fun i => f i = r), Eqn p q r (x i) := by
    intro i hi
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    exact hri ▸ he i hi
  obtain ⟨ha,hb,hd⟩ := quadratic_vanish (hij' _ hi' _ hj' hij) (hij' _ hi' _ hk' hik)
    (hij' _ hj' _ hk' hjk) (eqn i hi') (eqn j hj') (eqn k hk')
  exact not_identical hp hne ha hb hd

end LinearBound.ParaEq

end Directions
