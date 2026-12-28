module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A product of quadratics on a low-degree monomial fibre
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Polynomial

namespace Directions.Biquad

variable {a b c d e f D k : ℂ} {i j : ℕ} {S : Finset (ℂ × ℂ)}

/-- On the graph x y^j = k, clearing y^(2j) leaves degree at most 2j+2. -/
theorem card_graph
    (ha : a ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hk : ∀ p ∈ S, p.1*p.2^j = k) :
    S.card ≤ 2*j+2 := by
  rcases S.eq_empty_or_nonempty with hem | ⟨u, hu⟩
  · simp [hem]
  let T : ℂ[X] :=
    (C (a*k^2)+C (b*k)*X^j+C c*(X^j)^2)*(C d*X^2+C e*X+C f) -
     C (D*k)*X^j*X
  have hdeg : T.natDegree ≤ 2*j+2 := by
    unfold T
    compute_degree
    omega
  have hn : T ≠ 0 := by
    suffices T.eval 0 ≠ 0 from fun he => this (by rw [he, eval_zero])
    by_cases hj : j = 0
    · have hi : u.1 = k := by simpa [hj] using hk u hu
      have hP : a*k^2+b*k+c ≠ 0 := by
        rw [← hi]
        intro h
        have hg := hPQ u hu
        rw [h, zero_mul] at hg
        exact mul_ne_zero (mul_ne_zero hD (hx u hu)) (hy u hu) hg.symm
      simpa [T,hj] using mul_ne_zero hP hf
    have hk₀ : k ≠ 0 := by
      rw [← hk u hu]
      exact mul_ne_zero (hx u hu) (pow_ne_zero _ (hy u hu))
    simpa [T,zero_pow hj] using mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hk₀)) hf
  have hr : S.card ≤ T.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ?_)
      change T.eval p.2 = 0
      simp only [T,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,← hk p hp]
      linear_combination (p.2^j)^2 * hPQ p hp
    intro p hp q hq he
    apply Prod.ext _ he
    apply mul_right_cancel₀ (pow_ne_zero j (hy q hq))
    rw [← he, hk p hp, he, hk q hq]
  exact hr.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))

/-- The second power splits into the two opposite values of x y^j. -/
theorem card_square
    (ha : a ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hk : ∀ p ∈ S, (p.1*p.2^j)^2 = k) :
    S.card ≤ 4*j+4 := by
  rcases S.eq_empty_or_nonempty with hem | ⟨u, hu⟩
  · simp [hem]
  let r := u.1*u.2^j
  let E (p : ℂ × ℂ) := p.1*p.2^j = r
  have h₁ : (S.filter E).card ≤ 2*j+2 := by
    apply card_graph (b:=b) (c:=c) (d:=d) (e:=e) (k:=r) ha hf hD
    · exact fun p hp => hx p (mem_filter.mp hp).1
    · exact fun p hp => hy p (mem_filter.mp hp).1
    · exact fun p hp => hPQ p (mem_filter.mp hp).1
    · exact fun _ hp => (mem_filter.mp hp).2
  have h₂ : (S.filter fun p => ¬E p).card ≤ 2*j+2 := by
    apply card_graph (b:=b) (c:=c) (d:=d) (e:=e) (k:=-r) ha hf hD
    · exact fun p hp => hx p (mem_filter.mp hp).1
    · exact fun p hp => hy p (mem_filter.mp hp).1
    · exact fun p hp => hPQ p (mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((hk p hp).trans (hk u hu).symm)).resolve_left he
  rw [← card_filter_add_card_filter_not (s:=S) E]
  omega

private theorem card_direct
    (ha : a ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0) (hj : j ≤ 2)
    (hs : i = 1 ∨ (i = 2 ∧ j ≠ 1))
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hk : ∀ p ∈ S, p.1^i*p.2^j = k) :
    S.card ≤ 8 := by
  rcases hs with rfl | ⟨rfl,hj₁⟩
  · simp only [pow_one] at hk
    exact (card_graph ha hf hD hx hy hPQ hk).trans (by omega)
  have ht : j = j/2*2 := by omega
  have hsq : ∀ p ∈ S, (p.1*p.2^(j/2))^2 = k := by
    intro p hp
    rw [mul_pow, ← pow_mul, ← ht]
    exact hk p hp
  exact (card_square ha hf hD hx hy hPQ hsq).trans (by omega)

/-- The product-of-quadratics equation has at most eight nonzero solutions on
any fixed monomial fibre of exponents at most two and positive total degree. -/
theorem card_le_eight
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hi : i ≤ 2) (hj : j ≤ 2) (hij : 0 < i+j)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2)
    (hk : ∀ p ∈ S, p.1^i*p.2^j = k) :
    S.card ≤ 8 := by
  by_cases hs : i = 1 ∨ (i = 2 ∧ j ≠ 1)
  · exact card_direct ha hf hD hj hs hx hy hPQ hk
  have hs' : j = 1 ∨ (j = 2 ∧ i ≠ 1) := by omega
  rw [← card_image_of_injective S (Equiv.prodComm ℂ ℂ).injective]
  apply card_direct (b:=e) (c:=f) (d:=a) (e:=b) (k:=k) hd hc hD hi hs'
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hy q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact hx q hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    change (d*q.2^2+e*q.2+f)*(a*q.1^2+b*q.1+c) = D*q.2*q.1
    rw [mul_comm, hPQ q hq, mul_right_comm]
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    change q.2^j*q.1^i = k
    rw [mul_comm, hk q hq]

end Directions.Biquad
