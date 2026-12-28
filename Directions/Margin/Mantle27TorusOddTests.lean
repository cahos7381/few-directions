module

public import Directions.Margin.Mantle27TorusIrreducible

/-!
# Squaring without sign exclusions
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)}

theorem twin_square_sixteen (hv : G.Valid A.R.natDegree)
    (hr : A.r = 0) (hp : A.R = twin) (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hy : ∀ p ∈ S, p.2 ≠ 0) (hg : ∀ p ∈ S, G.Holds A.r (p.1^2) (p.2^2)) :
    S.card ≤ 16 := by
  have hdeg := sq_degree hv
  rw [price,hp,twin_degree] at hdeg
  have ht (p) (hp : p ∈ S) : eval p.1 (C A.F.d*A.F.P^3) ≠ 0 := by
    rw [eval_mul,eval_C,eval_pow]
    exact mul_ne_zero A.F.hd (pow_ne_zero 3 (Fibre.val_ne (he p hp) (hy p hp)))
  exact (Fibre.resultant_bound (twin_sq_ne hr hp hv.hu) (A.sq_identity G) he hy ht
    (fun p hp => sq_pair (he p hp) (hg p hp))).trans hdeg

theorem twin_square_twelve (hv : G.Valid A.R.natDegree)
    (hr : A.r = 0) (hp : A.R = twin)
    (hU : A.R ∣ G.U.comp (X^2)) (hW : A.R ∣ G.W.comp (X^2))
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hg : ∀ p ∈ S, G.Holds A.r (p.1^2) (p.2^2)) :
    S.card ≤ 12 := by
  by_contra! hc
  have hP : A.F.P = A.R := by rw [A.eqP,hr,pow_zero,one_mul]
  have hz := twin_sq_ne hr hp hv.hu
  have hdeg : A.R.natDegree = 2 := by rw [hp,twin_degree]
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
