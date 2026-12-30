module

public import Lift30.Background.Structure.BorderTypeTight

/-!
# Orientation and origin rigidity for the punctured sequence
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem tail_rotation (hn : 7≤n) (hd : Distinct g (2*n-1)) (hg : g≠0)
    (hw : Distinct w (2*n-1)) (hz : z≠0) (hw' : w≠0)
    (hs : ∀ i, i≤n → i≠1 → ∃ j≤n, j≠1 ∧ g^j=z*w^i) : z=1 ∧ w=g := by
  have ht (i : ℕ) : ∃ r, i+1<n → r≤n ∧ r≠1 ∧ g^r=z*w^(i+2) := by
    by_cases he : i+1<n
    · obtain ⟨r,hr⟩ := hs (i+2) (by omega) (by omega)
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose v hv using ht
  have ha (i : ℕ) (h : i+1<n) := (hv i h).1
  have hb (i : ℕ) (h : i+1<n) := (hv i h).2.1
  have hc (i : ℕ) (h : i+1<n) := (hv i h).2.2
  have hi (i j : ℕ) (hi : i+1<n) (hj : j+1<n) (h : i≠j) : v i≠v j := by
    intro he
    have h' := hc i hi
    rw [he,hc _ hj] at h'
    have := hw.inj hw' (by omega) (by omega) (mul_left_cancel₀ hz h'.symm)
    omega
  have hm (i : ℕ) (h : i+3<n) : v i+v (i+2)=2*v (i+1) ∨
      (v (i+1)=0 ∧ n-1≤v i ∧ n-1≤v (i+2)) := by
    apply hole_midpoint hn hd hg (ha _ (by omega)) (ha _ (by omega)) (ha _ (by omega))
      (hb _ (by omega)) (hb _ (by omega)) (hb _ (by omega)) (hi _ _ (by omega) (by omega) (by omega))
    rw [hc _ (by omega),hc _ (by omega),hc _ (by omega),pow_add w (i+2) 2,
      show i+1+2=i+2+1 by omega,pow_succ w (i+2)]
    ring
  have h₀ : g^(v 0)=z*w^2 := hc 0 (by omega)
  have h₁ : g^(v 1)=z*w^3 := hc 1 (by omega)
  have h₂ : g^(v 0)*w=g^(v 1) := by rw [h₀,h₁,mul_assoc,←pow_succ]
  rcases tail_locations v hn ha hb (hi 0 1 (by omega) (by omega) (by decide))
      (fun _ => hole_midpoints v hn ha hm) with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h',show 3=2+1 by decide,pow_succ g 2] at h₂
    have he := mul_left_cancel₀ (pow_ne_zero _ hg) h₂
    rw [h,he] at h₀
    exact ⟨mul_right_cancel₀ (pow_ne_zero 2 hg) (by rw [one_mul,h₀.symm]),he⟩
  rw [h,h'] at h₂
  have hwg : g*w=1 := by
    apply mul_left_cancel₀ (pow_ne_zero (n-1) hg)
    rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega),mul_one,h₂]
  have hz' : g^(n+2)=z := by
    rw [pow_add,←h,h₀,mul_assoc,←mul_pow,mul_comm w,hwg,one_pow,mul_one]
  obtain ⟨j,hj,-,he⟩ := hs 0 (by omega) (by decide)
  rw [pow_zero,mul_one,←hz'] at he
  have := hd.inj hg (by omega) (by omega) he
  omega

end Turn.Margin

end Directions
