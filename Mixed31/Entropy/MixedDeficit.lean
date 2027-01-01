/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedRun

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! A base-b digit loses at most b-1 times the one-step translation
loss, with no dependence on the size of the finite set. -/

open Fibres Real

def chain (t : ℂ) := AddSubgroup.zmultiples t

def digit (A : Finset ℂ) (b : ℕ) (t x : ℂ) :=
  Real.log (Fibres.size A (chain t) x) - Real.log (Fibres.size A (chain ((b:ℂ)*t)) x)

variable {t : ℂ}

theorem chain_nested (b : ℕ) (t : ℂ) : chain ((b:ℂ)*t) ≤ chain t := by
  intro x hx
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hm : (b:ℂ)*t∈chain t := by
    rw [←nsmul_eq_mul]
    exact (chain t).nsmul_mem (AddSubgroup.mem_zmultiples t) b
  exact (chain t).zsmul_mem hm z

theorem chain_representatives (b : ℕ) (ht : t≠0) :
    Representatives (range b) (fun i => (i:ℂ)*t) (chain t) (chain ((b:ℂ)*t)) := by
  refine ⟨chain_nested b t,fun i _ => ?_,?_⟩
  · rw [←nsmul_eq_mul]
    exact (chain t).nsmul_mem (AddSubgroup.mem_zmultiples t) i
  intro i hi j hj he
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  rw [zsmul_eq_mul,←mul_assoc,←sub_mul] at hz
  have hd : (b:ℤ) ∣ (i:ℤ)-j := by
    refine ⟨z,?_⟩
    have hh := (mul_right_cancel₀ ht hz).symm
    rw [mul_comm] at hh
    exact_mod_cast hh
  rw [mem_range] at hi hj
  have hu := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr (by omega))
  omega

theorem deficit_explicit {A : Finset ℂ} {b e : ℕ} (hb : 1≤b) (ht : t≠0)
    (hs : Step A e t) :
    (∑ x∈A, max (Real.log b - digit A b t x) 0) ≤ ((b-1 : ℕ):ℝ) * e :=
  interval_deficit hb (chain_representatives b ht) hs

theorem deficit (b : ℕ) (hb : 2≤b) :
    ∃ C : ℝ, 0<C ∧ ∀ {A : Finset ℂ} {t : ℂ} {e : ℕ}, t≠0 → Step A e t →
      (∑ x∈A, max (Real.log b - digit A b t x) 0) ≤ C * e := by
  refine ⟨((b-1 : ℕ):ℝ),by exact_mod_cast (by omega : 0<b-1),?_⟩
  exact fun ht hs => deficit_explicit (by omega) ht hs

end Directions.Critical.ComplexGap.Mixed
