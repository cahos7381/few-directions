module

public import Directions.Margin.TorsionSample

/-!
# Counting double fibres by resultant multiplicities
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

/-- A primitive quadratic fibre d P(x)y² - J(x)y + f P(x) = 0. -/
structure Fibre where
  d : ℂ
  f : ℂ
  P : ℂ[X]
  J : ℂ[X]
  hd : d ≠ 0
  hf : f ≠ 0
  hp : P ≠ 0
  hj : J ≠ 0
  cop : IsCoprime P J
  pos : 0 < P.natDegree
  dp : P.natDegree ≤ 2
  dj : J.natDegree ≤ 2
  avoid : P.eval 0 ≠ 0 ∨ P = X ∧ J.coeff 1 ≠ 0

namespace Fibre

variable {F : Fibre} {S : Finset (ℂ × ℂ)}
  {x y : ℂ} {N D : ℂ[X]}

def Holds (F : Fibre) (x y : ℂ) : Prop :=
  F.d * F.P.eval x * y^2 - F.J.eval x * y + F.f * F.P.eval x = 0

def poly (F : Fibre) (N D : ℂ[X]) : ℂ[X] :=
  C F.d * F.P * N^2 - F.J * N * D + C F.f * F.P * D^2

def Splits (F : Fibre) : Prop := ∃ N D, D ≠ 0 ∧ F.poly N D = 0

theorem val_ne (he : F.Holds x y) (hy : y ≠ 0) : F.P.eval x ≠ 0 := by
  intro h
  have hj : F.J.eval x = 0 := by
    unfold Holds at he
    apply mul_right_cancel₀ hy
    rw [h] at he
    linear_combination -he
  obtain ⟨u,v,hu⟩ := F.cop
  have := congrArg (eval x) hu
  simp [h,hj] at this

theorem fibre_bound (x : ℂ) (he : ∀ p ∈ S, F.Holds p.1 p.2)
    (hy : ∀ p ∈ S, p.2 ≠ 0) (hx : ∀ p ∈ S, p.1 = x) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with hem | ⟨p,hp⟩
  · simp [hem]
  have hu : F.P.eval x ≠ 0 := hx p hp ▸ val_ne (he p hp) (hy p hp)
  let T := C (F.d*F.P.eval x)*X^2-C (F.J.eval x)*X+C (F.f*F.P.eval x)
  have ht : T ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp [T,F.hf,hu] at this
  have hd : T.natDegree ≤ 2 := by unfold T; compute_degree
  refine (few_zeros (x:=Prod.snd) T ht ?_ ?_).trans hd
  · intro p hp q hq h
    exact Prod.ext ((hx p hp).trans (hx q hq).symm) h
  intro p hp
  have h := he p hp
  rw [hx p hp] at h
  simpa [T,Holds] using h

theorem root_of_pair {T R : ℂ[X]} (hR : F.poly N D = T*R)
    (ht : T.eval x ≠ 0) (he : F.Holds x y) (hl : D.eval x*y = N.eval x) :
    R.eval x = 0 := by
  apply mul_left_cancel₀ ht
  rw [mul_zero,← eval_mul,← hR]
  simp only [poly,eval_sub,eval_mul,eval_add,eval_pow,eval_C,← hl]
  unfold Holds at he
  linear_combination (D.eval x)^2 * he

theorem mult_two {T R : ℂ[X]} (hr : R ≠ 0) (hR : F.poly N D = T*R)
    (ht : T.eval x ≠ 0) (hn : N.eval x = 0) (hd : D.eval x = 0) :
    2 ≤ rootMultiplicity x R := by
  have htr : T * R ≠ 0 := mul_ne_zero (fun h => ht (by rw [h,eval_zero])) hr
  have h : 2 ≤ rootMultiplicity x (T*R) := by
    rw [le_rootMultiplicity_iff htr,← hR]
    obtain ⟨n,hN⟩ := dvd_iff_isRoot.mpr (show N.IsRoot x from hn)
    obtain ⟨d,hD⟩ := dvd_iff_isRoot.mpr (show D.IsRoot x from hd)
    refine ⟨F.poly n d,?_⟩
    rw [hN,hD]
    unfold poly
    ring
  rw [rootMultiplicity_mul htr,rootMultiplicity_eq_zero (show ¬ T.IsRoot x from ht),
    zero_add] at h
  exact h

theorem resultant_bound {T R : ℂ[X]} (hr : R ≠ 0) (hR : F.poly N D = T*R)
    (he : ∀ p ∈ S, F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (ht : ∀ p ∈ S, T.eval p.1 ≠ 0)
    (hl : ∀ p ∈ S, D.eval p.1*p.2 = N.eval p.1) :
    S.card ≤ R.natDegree := by
  have hm : Set.MapsTo (fun p : ℂ × ℂ => p.1) (S : Set (ℂ × ℂ)) (R.roots.toFinset : Set ℂ) := by
    intro p hp
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr
      (root_of_pair hR (ht p hp) (he p hp) (hl p hp)))
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans _ (card_roots' R)
  rw [← Multiset.toFinset_sum_count_eq]
  apply Finset.sum_le_sum
  intro x hx
  rw [count_roots]
  have hp : 0 < rootMultiplicity x R :=
    (rootMultiplicity_pos hr).mpr ((Polynomial.mem_roots hr).mp (Multiset.mem_toFinset.mp hx))
  let A := S.filter (fun p => p.1 = x)
  change A.card ≤ rootMultiplicity x R
  by_cases hb : 1 < A.card
  · obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hb
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    obtain ⟨hq,h₂⟩ := mem_filter.mp hq
    have h₃ := hl p hp
    have h₄ := hl q hq
    rw [h₁] at h₃
    rw [h₂] at h₄
    have hd : D.eval x = 0 := by
      by_contra h
      exact hne (Prod.ext (h₁.trans h₂.symm) (mul_left_cancel₀ h (h₃.trans h₄.symm)))
    have hn : N.eval x = 0 := by rw [← h₃,hd,zero_mul]
    have ht' := ht p hp
    rw [h₁] at ht'
    exact (fibre_bound x (fun p hp => he p (mem_filter.mp hp).1)
      (fun p hp => hy p (mem_filter.mp hp).1)
      (fun p hp => (mem_filter.mp hp).2)).trans (mult_two hr hR ht' hn hd)
  omega

end Fibre
end Directions.Biquad
