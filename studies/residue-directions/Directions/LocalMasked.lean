/- Few Directions Project. Apache-2.0. -/
module

public import Directions.LocalBinomial

/-!
# Piecewise polynomial interpolation with missing cross pairs

A polynomial J of degree t clears the exceptional pairs. Applying a
Hasse derivative of order k just above t and divisible by a suitable
power of p only costs an additional t in the degree estimate.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse

variable {F : Type*} [Field F] {p e n t M k j L : ℕ}

theorem choose_multiple_le (hp : p.Prime) (hk : p^j ∣ k)
    {i : ℕ} (hi : k ≤ i) (hin : i ≤ n) :
    (i.choose k).factorization p ≤ Nat.log p n - j := by
  rw [Nat.factorization_choose hp hi (Nat.lt_succ_of_le (Nat.log_mono_right hin))]
  apply le_trans (b:= (Ico (j+1) (Nat.log p n + 1)).card)
  · apply card_le_card
    intro s hs
    obtain ⟨hs,hl⟩ := mem_filter.mp hs
    refine mem_Ico.mpr ⟨?_,(mem_Ico.mp hs).2⟩
    by_contra! he
    rw [Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p (show s ≤ j by omega)).trans hk),
      zero_add] at hl
    exact (Nat.mod_lt _ (pow_pos hp.pos s)).not_ge hl
  rw [Nat.card_Ico]
  omega

theorem multiple_binomial (V : Gauge F) [CharZero F]
    (hp : p.Prime) (he : 0 < e) (hv : V.ord (p:F) = (e:ℤ))
    (hk : p^j ∣ k) :
    ∀ i : ℕ, k ≤ i → i ≤ n →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (↑(e*(Nat.log p n - j)) : ℤ) := by
  intro i hi hin
  have hc := (Nat.choose_pos hi).ne'
  refine ⟨Nat.cast_ne_zero.mpr hc,?_⟩
  rw [V.ord_natCast hp (by omega) _ hc,hv,← Nat.cast_mul]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (choose_multiple_le hp hk hi hin))

theorem next_multiple {q : ℕ} (hq : 0 < q) (t : ℕ) :
    ∃ k : ℕ, t < k ∧ k ≤ t+q ∧ q ∣ k := by
  refine ⟨q * (t/q + 1), ?_, ?_, dvd_mul_right ..⟩
  · rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt t hq
    have := Nat.div_add_mod t q
    omega
  · rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

theorem not_low_degree (A B : Finset F) (H J : F[X])
    (hA : t < A.card) (hB : t < B.card)
    (hj : J.natDegree ≤ t) (hj0 : J ≠ 0)
    (h0 : ∀ x ∈ A, H.eval x = 0) (h1 : ∀ x ∈ B, H.eval x = J.eval x) :
    t < H.natDegree := by
  by_contra! h
  have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero H (f:=fun x : A => (x:F))
    Subtype.val_injective (fun x => h0 _ x.property) (by simpa using h.trans_lt hA)
  apply hj0
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero J (f:=fun x : B => (x:F))
    Subtype.val_injective (fun x => by rw [← h1 _ x.property,he,eval_zero])
    (by simpa using hj.trans_lt hB)

theorem masked_degree (V : Gauge F) (A B : Finset F) (a b : F) (H J : F[X])
    (hab : a ≠ b) (hsep : V.ord (a-b) = 0)
    (ha : ∀ x ∈ A, V.ge 1 (x-a)) (hb : ∀ x ∈ B, V.ge 1 (x-b))
    (hk : 0 < k) (hj : J.natDegree < k) (hd : J.natDegree < H.natDegree)
    (h0 : ∀ x ∈ A, H.eval x = 0) (h1 : ∀ x ∈ B, H.eval x = J.eval x)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ H.natDegree →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ)) :
    A.card+B.card ≤ H.natDegree+k+2*L := by
  have h1' (x) (hx : x ∈ B) : (H-J).eval x = 0 := by
    rw [eval_sub,h1 _ hx,sub_self]
  have hjd := natDegree_sub_eq_left_of_natDegree_lt hd
  by_cases h : k ≤ H.natDegree
  · let S : Finset F := {a,b}
    let r (x : F) := if x = a then A.card - (k+L) else B.card - (k+L)
    have hc : S.Nonempty := ⟨a,mem_insert_self ..⟩
    have hsep' (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : x ≠ y) : V.ord (x-y) = 0 := by
      simp only [S,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · contradiction
      · exact hsep
      · rw [← neg_sub,V.ord_neg]
        exact hsep
      · contradiction
    have hg := hasse_ne_zero H k h hk (hbin _ h le_rfl).1
    have ht : ∑ x ∈ S, r x ≤ (hasseDeriv k H).natDegree := by
      apply V.orders_le S _ r hc hg hsep'
      intro x hx v hv
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [show r x = A.card-(k+L) by simp [r]]
        exact V.low_hasse A H x 0 k L hk hbin ha h0 v hv
      · rw [show r x = B.card-(k+L) by simp [r,Ne.symm hab]]
        have he : hasseDeriv k (H-J) = hasseDeriv k H := by
          rw [map_sub,hasseDeriv_eq_zero_of_lt_natDegree _ _ hj,sub_zero]
        rw [← he] at hv ⊢
        exact V.low_hasse B (H-J) x 0 k L hk (by rwa [hjd]) hb h1' v hv
    have hm := ht.trans (natDegree_hasseDeriv_le H k)
    rw [show S = {a,b} from rfl,sum_pair hab] at hm
    simp only [r,ite_eq_left rfl,ite_eq_right (Ne.symm hab)] at hm
    omega
  have ha' := Gauge.cardinal_small_degree A H 0 (by omega) h0
  have hb' := Gauge.cardinal_small_degree B (H-J) 0 (by omega) h1'
  omega

theorem masked_two (V : Gauge F) [CharZero F]
    (hp : p.Prime) (he : 0 < e) (hv : V.ord (p:F) = (e:ℤ))
    (A B : Finset F) (a b : F) (H J : F[X])
    (hab : a ≠ b) (hsep : V.ord (a-b) = 0)
    (ha : ∀ x ∈ A, V.ge 1 (x-a)) (hb : ∀ x ∈ B, V.ge 1 (x-b))
    (hA : t < A.card) (hB : t < B.card) (hn : A.card+B.card ≤ n)
    (hh : H.natDegree ≤ M+t) (hj : J.natDegree ≤ t) (hj0 : J ≠ 0)
    (h0 : ∀ x ∈ A, H.eval x = 0) (h1 : ∀ x ∈ B, H.eval x = J.eval x) :
    A.card+B.card ≤ M+2*t+p^(Nat.log p e)+2*(e*(Nat.log p n - Nat.log p e)) := by
  have hd := not_low_degree A B H J hA hB hj hj0 h0 h1
  obtain ⟨k,hk,hk',hk''⟩ := next_multiple (pow_pos hp.pos (Nat.log p e)) t
  by_cases h : H.natDegree ≤ n
  · have hu := masked_degree V A B a b H J hab hsep ha hb (k:=k) (by omega)
      (hj.trans_lt hk) (hj.trans_lt hd) h0 h1 (L:=e*(Nat.log p n - Nat.log p e))
      (fun i hi hi' => multiple_binomial V hp he hv hk'' i hi (hi'.trans h))
    omega
  omega

theorem masked_two_easy (V : Gauge F) [CharZero F]
    (hp : p.Prime) (he : 0 < e) (hv : V.ord (p:F) = (e:ℤ))
    (A B : Finset F) (a b : F) (H J : F[X])
    (hab : a ≠ b) (hsep : V.ord (a-b) = 0)
    (ha : ∀ x ∈ A, V.ge 1 (x-a)) (hb : ∀ x ∈ B, V.ge 1 (x-b))
    (hA : t < A.card) (hB : t < B.card) (hn : A.card+B.card ≤ n)
    (hh : H.natDegree ≤ M+t) (hj : J.natDegree ≤ t) (hj0 : J ≠ 0)
    (h0 : ∀ x ∈ A, H.eval x = 0) (h1 : ∀ x ∈ B, H.eval x = J.eval x) :
    A.card+B.card ≤ M+2*t+2*(e*(2+Nat.log 2 (n/e))) := by
  have := masked_two V hp he hv A B a b H J hab hsep ha hb hA hB hn hh hj hj0 h0 h1
  have := loss_le hp he n
  omega

end Directions.LocalHasse

