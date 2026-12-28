module

public import Directions.Occupancy.Fan
public import Mathlib.Tactic.ComputeDegree

/-!
# Matching direction fans from two off-centre exceptional points

Write s = r t. The parallelism condition and its (u,v)-translate are
quadratic in t. A small resultant in r, with an explicit nonzero constant
term, bounds the number of matched sample pairs for those shifts.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace DoubleFan

open Polynomial Grid

variable {p q t s r u v : ℂ}

def A (p q u v : ℂ) : ℂ[X] :=
  C (conj p*u*v^2)*X - C (conj q*u^2*v)

def B (p q u v : ℂ) : ℂ[X] :=
  C (u^2) - C (v^2)*X^2 + C (u*v*(p*conj q-q*conj p))*X

def D (p q u v : ℂ) : ℂ[X] := C (q*v)*X - C (p*u)

def res (p q u v : ℂ) : ℂ[X] :=
  X * (A p q 1 1 * D p q u v - A p q u v * D p q 1 1)^2 -
    (A p q 1 1 * B p q u v - A p q u v * B p q 1 1) *
    (B p q 1 1 * D p q u v - B p q u v * D p q 1 1)

theorem res_degree (p q u v : ℂ) : (res p q u v).natDegree ≤ 6 := by
  unfold res A B D
  compute_degree

theorem res_ne (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (hu1 : u ≠ 1) (hv : v ≠ 1) :
    res p q u v ≠ 0 := by
  have h : eval 0 (res p q u v) =
      -(conj q * u^2 * (v-1)) * (p*u*(u-1)) := by
    simp [res,A,B,D]
    ring
  intro he
  rw [he,eval_zero] at h
  exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by simpa using hq) (pow_ne_zero _ hu)) (sub_ne_zero.mpr hv)))
    (mul_ne_zero (mul_ne_zero hp hu) (sub_ne_zero.mpr hu1))) h.symm

theorem eliminate {a b d a' b' d' : ℂ}
    (h : r*a*t^2+b*t+d = 0) (h' : r*a'*t^2+b'*t+d' = 0) :
    r*(a*d'-a'*d)^2 - (a*b'-a'*b)*(b*d'-b'*d) = 0 := by
  have h₁ : a*d'-a'*d = -(a*b'-a'*b)*t := by linear_combination a*h' - a'*h
  have h₂ : b*d'-b'*d = r*(a*b'-a'*b)*t^2 := by linear_combination b*h' - b'*h
  rw [h₁,h₂]
  ring

def Eqn (p q u v r t : ℂ) : Prop :=
  r * eval r (A p q u v) * t^2 + eval r (B p q u v) * t + eval r (D p q u v) = 0

theorem fan_eqn (ht : t ≠ 0) (hx : ‖u*t‖ = 1) (hy : ‖v*s‖ = 1)
    (hp : ‖p‖ ≠ 1) (hq : ‖q‖ ≠ 1)
    (he : fan p (u*t) = fan q (v*s)) (hr : s = r*t) :
    Eqn p q u v r t := by
  have h₁ := (circleRatio_at one_ne_zero one_ne_zero hx
    (show u*t ≠ p from fun h => hp (h ▸ hx))).eq
  have h₂ := (circleRatio_at one_ne_zero one_ne_zero hy
    (show v*s ≠ q from fun h => hq (h ▸ hy))).eq
  simp only [circleRatio, one_pow, one_mul, div_one, he, hr] at h₁ h₂
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  simp only [A,B,D,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linear_combination -(1-conj q*(v*(r*t)))*h₁ + (1-conj p*(u*t))*h₂

theorem res_root (h : Eqn p q 1 1 r t) (h' : Eqn p q u v r t) :
    eval r (res p q u v) = 0 := by
  simp only [res,eval_sub,eval_pow,eval_mul,eval_X]
  exact eliminate h h'

theorem not_identical (hq : ‖q‖ ≠ 1) (hneq : p ≠ q) (hne : p ≠ -q)
    (hb : eval r (B p q 1 1) = 0) (hd : eval r (D p q 1 1) = 0)
    (hr : ‖r‖ = 1) : False := by
  simp [D] at hd
  have hp : p = q*r := (sub_eq_zero.mp hd).symm
  rw [hp] at hb
  simp [B] at hb
  have h : r^2 = 1 := by
    have hn : q*conj q - 1 ≠ 0 := by
      intro h
      have hc := sub_eq_zero.mp h
      rw [Complex.mul_conj'] at hc
      have h2 : ‖q‖ ^ 2 = 1 := by exact_mod_cast hc
      exact hq (by nlinarith [norm_nonneg q])
    apply mul_left_cancel₀ hn
    linear_combination hb + q*conj q * unit_conj hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show r^2 = (1 : ℂ)^2 by rwa [one_pow]) with he | he
  · exact hneq (by rw [hp,he,mul_one])
  exact hne (by rw [hp,he,mul_neg_one])

theorem few {ι : Type*} {T : Finset ι} {x y : ι → ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1)
    (hneq : p ≠ q) (hne : p ≠ -q)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hx : ∀ i ∈ T, ‖x i‖ = 1) (hy : ∀ i ∈ T, ‖y i‖ = 1)
    (hi : ∀ i ∈ T, ∀ j ∈ T, x i = x j → y i = y j → i = j)
    (hf : ∀ i ∈ T, fan p (x i) = fan q (y i))
    (hg : ∀ i ∈ T, fan p (u*x i) = fan q (v*y i)) : T.card ≤ 12 := by
  classical
  let f := fun i => y i / x i
  have hr (i) (h : i ∈ T) : y i = f i * x i := (div_mul_cancel₀ _ (unit_ne (hx i h))).symm
  have he (i) (h : i ∈ T) : Eqn p q 1 1 (f i) (x i) :=
    fan_eqn (unit_ne (hx i h)) (by rw [one_mul,hx i h])
      (by rw [one_mul,hy i h]) hp' hq' (by simpa using hf i h) (hr i h)
  have hl : (T.image f).card ≤ 6 := by
    by_contra! hc
    apply res_ne hp hq (unit_ne hu) hu1 hv1
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image f) _
      (lt_of_le_of_lt (res_degree ..) hc)
    intro r h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    apply res_root (he i hi)
    exact fan_eqn (unit_ne (hx i hi)) (by rw [norm_mul,hu,hx i hi,one_mul])
      (by rw [norm_mul,hv,hy i hi,one_mul]) hp' hq' (hg i hi) (hr i hi)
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
  obtain ⟨_,hb,hd⟩ := quadratic_vanish (hij' _ hi' _ hj' hij) (hij' _ hi' _ hk' hik)
    (hij' _ hj' _ hk' hjk) (eqn i hi') (eqn j hj') (eqn k hk')
  obtain ⟨hi,hi''⟩ := mem_filter.mp hi'
  exact not_identical hq' hneq hne hb hd (by rw [← hi'']; unfold f; rw [norm_div,
    hx _ hi,hy _ hi,div_one])

end DoubleFan

end Directions
