/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridResidue
public import Grid31.Pell.PellDivisors

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! The strict loss unless the compressed modulus is exactly six. -/

/-- A product bound for each subset of primes. -/
theorem prime_product (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    T = {2,3} ∨ 15*4^T.card ≤ 32*∏ p ∈ T, p := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hh : ∃ p ∈ T, 5 ≤ p
    · obtain ⟨p,hp,hq⟩ := hh
      have hs := ih _ (erase_ssubset hp) fun r hr => ht r (mem_of_mem_erase hr)
      right
      rw [← card_erase_add_one hp,← mul_prod_erase T (fun x => x) hp,pow_succ]
      rcases hs with he|he
      · rw [he]
        norm_num
        omega
      have hv := Nat.mul_le_mul_right (∏ x ∈ T.erase p, x) (show 4 ≤ p by omega)
      nlinarith only [hv,he]
    push Not at hh
    have hsub : T ⊆ {2,3} := by
      intro p hp
      have ht' := ht p hp
      have hc := hh p hp
      simp only [mem_insert,mem_singleton]
      have := ht'.two_le
      have := ht'.eq_two_or_odd
      omega
    by_cases hc : 2 ≤ T.card
    · exact .inl (eq_of_subset_of_card_le hsub (card_le_two.trans hc))
    right
    rcases (show T.card = 0 ∨ T.card = 1 by omega) with he|he
    · rw [card_eq_zero.mp he]
      simp
    obtain ⟨p,hp⟩ := card_eq_one.mp he
    subst T
    have := (ht p (mem_singleton_self _)).two_le
    simp
    omega

def labels (M : ℕ) : ℕ := 2 ^ M.primeFactors.card

theorem label_bounds {M : ℕ} (hm : 0 < M) :
    (M = 6 ∧ labels M = 4) ∨ 15*labels M^2 ≤ 32*M := by
  have hd := Nat.prod_primeFactors_dvd M
  rcases prime_product M.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) with he|he
  · rw [he] at hd
    have hx : 6 ∣ M := by simpa using hd
    have hy : labels M = 4 := by
      rw [labels,he]
      norm_num
    rw [hy]
    omega
  right
  have hl : labels M ^ 2 = 4 ^ M.primeFactors.card := by
    rw [labels,← pow_mul,mul_comm, pow_mul]
    rfl
  rw [hl]
  exact he.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hd))

theorem labels_le {M : ℕ} (hm : 0 < M) : labels M ≤ M.divisors.card := by
  rw [Nat.card_divisors hm.ne',labels,← prod_const]
  apply Finset.prod_le_prod
  intro p hp
  have hh : M.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff,Nat.support_factorization]
    exact hp
  omega

/-- Error control uniform in the modulus, down to modulus one. -/
def FewLabels (N : ℕ) : Prop :=
  ∀ M, 0 < M → M ≤ N^40 → 100*labels M^2 ≤ N

theorem few_labels : ∀ᶠ N in atTop, FewLabels N := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (smallDivisors 160)
  filter_upwards [eventually_ge_atTop (100*b^2),eventually_ge_atTop 10000] with N hN hL
  intro M hm hM
  rcases le_total M b with h|h
  · have hc := (labels_le hm).trans ((Nat.card_divisors_le_self _).trans h)
    exact (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hc 2)).trans hN
  have hl : labels M^4 ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 40 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (labels_le hm) 160).trans ((hb M h).trans hM)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,pow_two N]
  exact Nat.mul_le_mul hL hl

theorem rate_loss {M R A : ℕ} (hm : 0 < M) (hr : 0 < R) (ha : A ≤ labels M)
    (he : M ≠ 6 ∨ R ≠ 1 ∨ A < 4) : 15*A^2 ≤ 32*(M*R) := by
  rcases label_bounds hm with ⟨rfl,h⟩|h
  · rcases he with h'|h'|h'
    · exact (h' rfl).elim
    · have : A ^ 2 ≤ 4^2 := Nat.pow_le_pow_left (ha.trans_eq h) _
      omega
    · have : A ^ 2 ≤ 3^2 := Nat.pow_le_pow_left (show A ≤ 3 by omega) _
      omega
  exact (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left ha 2)).trans
    (h.trans (Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_right M hr)))

/-- Two sides of the vertex, at most A codes on each side, and
at most x+1 parameters per code on that side. -/
theorem subcritical {n N A x V : ℕ}
    (h₁ : 15*A^2 ≤ 32*V) (h₂ : 100*A^2 ≤ N)
    (h₃ : V*x^2 ≤ N) (h₄ : n ≤ (x+1)*(2*A)) : n^2 ≤ 10*N := by
  have h₅ : 8*(x+1)^2 ≤ 9*x^2+72 := by nlinarith [sq_nonneg ((x:ℤ)-8)]
  have h₆ := Nat.mul_le_mul_right (x^2) h₁
  have h₇ := Nat.mul_le_mul_left (A^2) h₅
  nlinarith only [h₂,h₃,h₆,h₇,Nat.pow_le_pow_left h₄ 2]

end Directions.Grid
