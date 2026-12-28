module

public import Directions.Margin.Mantle27TorusEighty

/-!
# Removing the fixed intersection at the double root
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

theorem find_nonzero_short (hv : G.Valid A.R.natDegree)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hc : 4*A.R.natDegree < S.card) :
    ∃ p ∈ S, G.U.eval (p.1^2) ≠ 0 := by
  by_contra! h
  let Q := G.U.comp (X^2)
  have hq : Q ≠ 0 := by
    intro hq
    have hd : Q.natDegree = 0 := by rw [hq,natDegree_zero]
    unfold Q at hd hq
    rw [natDegree_comp,natDegree_X_pow] at hd
    obtain ⟨z,hz⟩ := natDegree_eq_zero.mp (show G.U.natDegree = 0 by omega)
    rw [← hz,C_comp] at hq
    exact hv.hu (hz.symm.trans hq)
  have ht : Set.MapsTo (fun p : ℂ × ℂ => p.1) (S : Set (ℂ × ℂ))
      (Q.roots.toFinset : Set ℂ) := by
    intro p hp
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ?_)
    change Q.eval p.1 = 0
    simp only [Q,eval_comp,eval_pow,eval_X,h p hp]
  have hcard : S.card ≤ 2*Q.natDegree := by
    rw [card_eq_sum_card_fiberwise ht]
    have hu := (Multiset.toFinset_card_le Q.roots).trans (card_roots' Q)
    rw [mul_comm]
    apply le_trans _ (Nat.mul_le_mul_right 2 hu)
    rw [← Finset.sum_const_nat (s:=Q.roots.toFinset) (f:=fun _ => 2) (m:=2) (by simp)]
    apply Finset.sum_le_sum
    intro x _
    exact Fibre.fibre_bound x (fun p hp => he p (mem_filter.mp hp).1)
      (fun p hp => hy p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)
  unfold Q at hcard
  rw [natDegree_comp,natDegree_X_pow] at hcard
  have := hv.du
  omega

theorem sign_contradiction_short (hv : G.Valid A.R.natDegree)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hx : ∀ p ∈ S, p.1 ≠ 0)
    (hy : ∀ p ∈ S, p.2 ≠ 0) (hc : 4*A.R.natDegree < S.card)
    (hs : Free S Prod.fst Prod.snd A.F.Holds) (hz : A.sqD G = 0) :
    False := by
  obtain ⟨p,hp,hu⟩ := find_nonzero_short hv he hy hc
  have h₁ := he p hp
  have h₂ := Fibre.val_ne h₁ (hy p hp)
  have h₃ := parity_of_zero hz (hx p hp) hu
  have hneg (t : ℂ) (ht : Sign t) (hg : A.F.Holds (-p.1) (t*p.2)) : False := by
    have h := (hs p hp (-1) t (.inr rfl) ht (by simpa using hg)).1
    norm_num at h
  unfold Fibre.Holds at h₁
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with h|h
  · apply hneg 1 (.inl rfl)
    unfold Fibre.Holds
    apply mul_left_cancel₀ h₂
    linear_combination A.F.P.eval (-p.1)*h₁ - p.2*h
  apply hneg (-1) (.inr rfl)
  unfold Fibre.Holds
  apply mul_left_cancel₀ h₂
  linear_combination A.F.P.eval (-p.1)*h₁ + p.2*h


theorem clean_square (hv : G.Valid A.R.natDegree)
    (hdeg : A.R.natDegree = 2) (hr : A.r = 0)
    (hU : A.R ∣ G.U.comp (X^2)) (hW : A.R ∣ G.W.comp (X^2))
    (hn : ¬ A.F.Splits) (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hs : Free S Prod.fst Prod.snd A.F.Holds)
    (hg : ∀ p ∈ S, G.Holds A.r (p.1^2) (p.2^2)) :
    S.card ≤ 12 := by
  by_contra! hc
  have hP : A.F.P = A.R := by rw [A.eqP,hr,pow_zero,one_mul]
  have hz : A.sqResult G ≠ 0 := by
    intro hz
    have hh := A.sq_identity G
    rw [hz,mul_zero] at hh
    have hD := (mul_eq_zero.mp (zero_root hn hh).1).resolve_left A.F.hj
    exact sign_contradiction_short hv he hx hy (by omega) hs hD
  have hd : A.R ∣ A.sqD G := by
    apply dvd_add (dvd_mul_of_dvd_left hU _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  have hE : A.R ∣ A.sqE G :=
    dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hW _)
  have hR : A.R^2 ∣ A.sqResult G := by
    apply dvd_sub (pow_dvd_pow_of_dvd
      (dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hE _)) _)
    rw [pow_two A.R]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hE _) hd
  obtain ⟨Q,hQ⟩ := hR
  have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ.symm.trans_ne hz)
  have hqd : Q.natDegree ≤ 12 := by
    have hd := sq_degree hv
    rw [hQ,natDegree_mul (pow_ne_zero 2 A.rne) hq,natDegree_pow,hdeg,price,hdeg] at hd
    omega
  have hraw := A.sq_identity G
  rw [hQ,← mul_assoc] at hraw
  have ht (p) (hp : p ∈ S) : eval p.1 (C A.F.d*A.F.P^3*A.R^2) ≠ 0 := by
    have hvp := Fibre.val_ne (he p hp) (hy p hp)
    rw [← hP,eval_mul,eval_mul,eval_C,eval_pow,eval_pow]
    exact mul_ne_zero (mul_ne_zero A.F.hd (pow_ne_zero 3 hvp)) (pow_ne_zero 2 hvp)
  exact hc.not_ge ((Fibre.resultant_bound hq hraw he hy ht
    (fun p hp => sq_pair (he p hp) (hg p hp))).trans hqd)

end Frame
end Directions.Biquad
