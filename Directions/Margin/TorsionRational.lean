module

public import Directions.Margin.TorsionMobius

/-!
# Rational components of a double fan have degree one

After cancellation of the common factor, both denominators corresponding
to the values infinity and the pole of the second fan divide a linear
polynomial. This also treats reducible double fans.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

open Polynomial

variable {p q : ℂ} {N D : ℂ[X]}

def den (p : ℂ) := 1-C (conj p)*X
def num (p : ℂ) := X*(X-C p)
def mid (p q : ℂ) := C (conj q)*num p - C q*den p

def rel (p q x y : ℂ) : Prop :=
  (1-conj p*x)*y^2 + (conj q*(x*(x-p))-q*(1-conj p*x))*y = x*(x-p)

def poly (p q : ℂ) (N D : ℂ[X]) :=
  den p*N^2+mid p q*N*D-num p*D^2

theorem reduce (hd : D ≠ 0) :
    ∃ g n d : ℂ[X], g ≠ 0 ∧ N = g*n ∧ D = g*d ∧ IsCoprime n d := by
  classical
  have hg : GCDMonoid.gcd N D ≠ 0 := gcd_ne_zero_of_right hd
  exact ⟨_,_,_,hg,(EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left ..)).symm,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right ..)).symm,
    isCoprime_div_gcd_div_gcd hd⟩

theorem cancel {g : ℂ[X]} (hg : g ≠ 0) (he : poly p q (g*N) (g*D) = 0) :
    poly p q N D = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hg)
  unfold poly at he ⊢
  linear_combination he

theorem den_ne (p : ℂ) : den p ≠ 0 := by
  intro h
  have he := congrArg (eval 0) h
  simp [den] at he

theorem small (hc : IsCoprime N D) (he : poly p q N D = 0)
    (hq : q ≠ 0) (ho : ‖q‖ ≠ 1) : N.natDegree ≤ 1 ∧ D.natDegree ≤ 1 := by
  have hd : (den p).natDegree ≤ 1 := by unfold den;compute_degree
  have h₁ : D ∣ den p := by
    apply hc.symm.pow_right (n := 2) |>.dvd_of_dvd_mul_right
    refine ⟨num p*D-mid p q*N,?_⟩
    unfold poly at he
    linear_combination he
  let W := D-C (conj q)*N
  have hw : IsCoprime W N := by
    simpa [W,sub_eq_add_neg] using hc.symm.add_mul_right_left (-C (conj q))
  have hu : 1-C q*C (conj q) ≠ 0 := by
    rw [←map_mul,←map_one C,←map_sub,C_ne_zero]
    exact sub_ne_zero.mpr (Ne.symm (Polar.off ho))
  have h₂ : W ∣ den p := by
    have hu' : IsCoprime W (1-C q*C (conj q)) := by
      have hunit : IsUnit (1-C q*C (conj q)) := by
        rw [←map_mul,←map_one C,←map_sub] at hu ⊢
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hu))
      obtain ⟨w,hw⟩ := hunit
      exact ⟨0,↑(w⁻¹),by rw [←hw];simp⟩
    apply hu'.dvd_of_dvd_mul_right
    apply hw.pow_right (n := 2) |>.dvd_of_dvd_mul_right
    refine ⟨num p*D+den p*C q*N,?_⟩
    unfold W
    unfold poly mid at he
    linear_combination he
  have hD := (natDegree_le_of_dvd h₁ (den_ne p)).trans hd
  have hW := (natDegree_le_of_dvd h₂ (den_ne p)).trans hd
  refine ⟨?_,hD⟩
  have h : D-W = C (conj q)*N := by unfold W;ring
  have hn := natDegree_sub_le D W
  rw [h,natDegree_C_mul (by simpa using hq : conj q ≠ 0)] at hn
  exact hn.trans (max_le hD hW)

theorem mixed {a b c d : ℂ} (hf : (Form.mk a b c d).Proper)
    (hp : ‖p‖ ≠ 1) (hne : p^2 ≠ q^2)
    (he : poly p q (C c*X+C d) (C a*X+C b) = 0) : (Form.mk a b c d).Mixed := by
  change a*d ≠ b*c at hf
  change (a ≠ 0 ∨ d ≠ 0) ∧ (b ≠ 0 ∨ c ≠ 0)
  constructor
  · by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have hn : b*c ≠ 0 := by simpa [ne_eq] using Ne.symm hf
    have hb := left_ne_zero_of_mul hn
    have hc := right_ne_zero_of_mul hn
    let Q := den p*C c^2*X + mid p q*C c*C b - (X-C p)*C b^2
    have hQ : Q = 0 := by
      apply (mul_eq_zero.mp _).resolve_left X_ne_zero
      unfold poly at he
      unfold Q
      simp only [map_zero,zero_mul,add_zero,zero_add,num] at he
      linear_combination he
    have h₁ : p*b = q*c := by
      have hv := congrArg (eval 0) hQ
      simp [Q,mid,den,num] at hv
      apply mul_left_cancel₀ hb
      linear_combination hv
    have h₂ : p*c = q*b := by
      have hv := congrArg (eval p) hQ
      simp [Q,mid,den,num] at hv
      apply mul_left_cancel₀ (mul_ne_zero
        (sub_ne_zero.mpr (Ne.symm (show conj p*p ≠ 1 by rw [mul_comm];exact Polar.off hp))) hc)
      linear_combination hv
    apply hne
    apply mul_left_cancel₀ hb
    linear_combination p*h₁+q*h₂
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  have hn : a*d ≠ 0 := by simpa using hf
  have hv := congrArg (eval 0) he
  simp [poly,mid,den,num] at hv
  exact right_ne_zero_of_mul hn hv

theorem graph {ι : Type*} {S : Finset ι} {x y : ι → ℂ} {h : ℕ}
    (hh : 0 < h) (hi : Set.InjOn x ↑S) (hj : Set.InjOn y ↑S)
    (arc : Arcs S x y h)
    (hp : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho : ‖q‖ ≠ 1) (hne : p^2 ≠ q^2)
    (hc : IsCoprime N D) (he : poly p q N D = 0)
    (hs : ∀ i ∈ S, D.eval (x i) ≠ 0 ∧ D.eval (x i)*y i = N.eval (x i)) :
    S.card ≤ 18 := by
  obtain ⟨hN,hD⟩ := small hc he hq ho
  rw [eq_X_add_C_of_natDegree_le_one hN,eq_X_add_C_of_natDegree_le_one hD] at he hs
  let F : Form := ⟨D.coeff 1,D.coeff 0,N.coeff 1,N.coeff 0⟩
  have hg : ∀ i ∈ S, F.Holds (x i) (y i) := by
    intro i h
    simpa [Form.Holds,F] using (hs i h).2
  by_contra! hl
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < S.card by omega)
  have ht : F.Top := by
    unfold Form.Top
    by_contra! h
    have hv := (hs i hi').1
    simp only [F] at h
    simp [h.1,h.2] at hv
  have hf := Form.proper_of_many (by decide : 0 < 1) (by omega) hi hj ht
    (by simpa only [pow_one] using hg)
  exact hl.not_ge (Form.bound hh hi hj arc hf (mixed hf hp hne he) hg)

end Torsion

end Directions
