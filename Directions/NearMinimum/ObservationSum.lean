module

public import Directions.NearMinimum.ObservationClass

/-!
# Adding the fifth-power bounds over all direction classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}

theorem sum_fifth {ι : Type*} {D : Finset ι} {f g : ι → ℕ} (n : ℕ)
    (hf : ∀ x ∈ D, f x ^ 5 ≤ n*g x ^ 5) :
    (∑ x ∈ D, f x)^5 ≤ n*(∑ x ∈ D, g x)^5 := by
  let X := ∑ x ∈ D, f x
  let Y := ∑ x ∈ D, g x
  by_cases hy : 0 < Y
  · by_contra! ht
    have hz : ∃ x ∈ D, X*g x ≤ Y*f x ∧ 0<g x := by
      by_contra! h
      have hv (x) (hx : x ∈ D) : Y*f x ≤ X*g x := by
        by_cases hg : g x=0
        · have hf' := hf x hx
          rw [hg,zero_pow (by decide),mul_zero] at hf'
          have he : f x = 0 := by
            by_contra! hh
            have := pow_pos (Nat.pos_of_ne_zero hh) 5
            omega
          rw [he,mul_zero]
          omega
        exact le_of_not_gt fun he => hg (Nat.eq_zero_of_le_zero (h x hx he.le))
      obtain ⟨x,hx,hg⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
      have hl := sum_lt_sum hv ⟨x,hx,lt_of_not_ge fun hh => hg (Nat.eq_zero_of_le_zero (h x hx hh))⟩
      rw [←mul_sum,←mul_sum] at hl
      exact (lt_irrefl (Y*X)) (hl.trans_eq (mul_comm X Y))
    obtain ⟨x,hx,hg,hx'⟩ := hz
    apply (Nat.mul_lt_mul_of_pos_right ht (pow_pos hx' 5)).not_ge
    calc
      _ = (X*g x)^5 := (mul_pow ..).symm
      _ ≤ (Y*f x)^5 := Nat.pow_le_pow_left hg 5
      _ = Y^5*f x^5 := mul_pow ..
      _ ≤ Y^5*(n*g x^5) := Nat.mul_le_mul_left _ (hf x hx)
      _ = _ := by change _ = n*Y^5*g x^5;ring
  have he : X = 0 := by
    apply sum_eq_zero
    intro x hx
    have h : g x ≤ Y := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) hx
    have hh := hf x hx
    rw [show g x=0 by omega,zero_pow (by decide),mul_zero] at hh
    by_contra! h'
    have := pow_pos (Nat.pos_of_ne_zero h') 5
    omega
  change X^5 ≤ _
  rw [he,zero_pow (by decide)]
  omega

def classes (I : Finset ℕ) (T : ℕ → Tri) := I.image fun i => sides (T i)

def group (I : Finset ℕ) (T : ℕ → Tri) (k : Key) := I.filter fun i => sides (T i)=k

def together (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) :=
  ∑ k ∈ classes I T, bill (group I T k) T V

theorem class_sum (I : Finset ℕ) (T : ℕ → Tri) :
    (∑ k ∈ classes I T, (group I T k).card) = I.card := by
  have ht := sum_fiberwise_of_maps_to (s:=I) (g:=fun i => sides (T i))
    (t:=classes I T) (fun _ hi => mem_image_of_mem _ hi) (fun _ => 1)
  simpa only [sum_const,smul_eq_mul,mul_one,group] using ht
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem class_bound (hm : ∀ k, (group I T k).card ≤ M) :
    (together I T V)^5 ≤ 65536*M*P.card^6*additive P*I.card^5 := by
  have he (k) (_ : k ∈ classes I T) :
      (bill (group I T k) T V)^5 ≤ 65536*M*P.card^6*additive P*(group I T k).card^5 := by
    have ht : group I T k ⊆ I := filter_subset ..
    apply ((cfg.restrict ht).single_class (k:=k) (fun _ hi => (mem_filter.mp hi).2)).trans
    linarith only [Nat.mul_le_mul_left (65536*P.card^6*additive P*(group I T k).card^5) (hm k)]
  have hh := sum_fifth _ he
  rw [class_sum] at hh
  exact hh

end Sample

end Observers

end Directions
