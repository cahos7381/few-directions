/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBCollect

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
variable {α β : L} {p k T : ℕ}

private def weight (k n : ℕ) : ℝ := if n=1 then k else 1

private theorem weight_nonneg (k n : ℕ) : 0≤weight k n := by
  unfold weight
  split <;> positivity

private theorem lower (hi : IsIntegral ℤ α) (hin : Function.Injective (fun n : ℕ => α^n))
    (hg : Good α 1) (hk : 2≤k) {S : Finset ℕ}
    (hs : S.card=k^2) (hp : ∀ p∈S, Nat.Prime p ∧ Good α p ∧ k≤p ∧ p≤T)
    (ha : ∀ p∈insert 1 S, Good α p) :
    (Module.finrank ℚ L:ℝ)*(k*(k:ℝ)^2*Real.log k) ≤
      ∑ m∈insert 1 S, ∑ n∈insert 1 S, weight k m*weight k n*block α m n := by
  let f := fun m n => weight k m*weight k n*block α m n
  have hf (m : ℕ) (hm : m∈insert 1 S) (n : ℕ) (hn : n∈insert 1 S) : 0 ≤ f m n :=
    mul_nonneg (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
      ((ha _ hm).nonneg (ha _ hn) hi hin)
  have he : 1∉S := fun h => (hp 1 h).1.ne_one rfl
  have hd : 0≤(Module.finrank ℚ L:ℝ) := by positivity
  calc
    _ = ∑ _m∈S, (k:ℝ)*((Module.finrank ℚ L:ℝ)*Real.log k) := by
      rw [sum_const,nsmul_eq_mul,hs,Nat.cast_pow]
      ring
    _ ≤ ∑ m∈S, ∑ n∈insert 1 S, f m n := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm',hg',hk',_⟩ := hp m hm
      have he' : weight k m=1 := ite_eq_right hm'.ne_one
      have he'' : weight k 1=(k:ℝ) := ite_eq_left rfl
      have hh := (mul_le_mul_of_nonneg_left (Real.log_le_log
        (by positivity : (0:ℝ)<k) (by exact_mod_cast hk' : (k:ℝ)≤m)) hd).trans
        (hg'.boost hg hm' hi hin)
      apply le_trans _ (single_le_sum (hf m (mem_insert_of_mem hm)) (mem_insert_self ..))
      unfold f
      rw [he',he'',one_mul]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun m hm _ =>
      sum_nonneg (hf m hm))

theorem estimate (hi : IsIntegral ℤ α) (hα : α≠0)
    (hnt : ∀ n : ℕ, 0<n → α^n≠1) (hg : Good α 1)
    (hk : 2≤k)
    (hT : (k:ℝ)^2 + k + Real.log (Module.finrank ℚ L : ℝ)/Real.log 2 ≤ Nat.primeCounting T) :
    let d := (Module.finrank ℚ L:ℝ)
    let s := (k:ℝ)^2
    let t := (k:ℝ)+s
    k*s*Real.log k ≤ 2*t*(k+s*T)*height α + t + 2*s*Real.log (d*t) := by
  intro d s t
  have hin := unique_powers hα hnt
  obtain ⟨S,hs,hp⟩ := select hα hg hT
  have he : 1∉S := fun h => (hp 1 h).1.ne_one rfl
  have hw (p : ℕ) (h : p∈S) : weight k p=1 := ite_eq_right (hp p h).1.ne_one
  have hw' : weight k 1=(k:ℝ) := ite_eq_left rfl
  have ha : ∀ p∈insert 1 S, Good α p := by
    intro p h
    rcases mem_insert.mp h with rfl|hh
    · exact hg
    exact (hp _ hh).2.1
  have ht : (∑ p∈insert 1 S, weight k p)=t := by
    rw [sum_insert he,hw',sum_congr rfl hw,sum_const,nsmul_eq_mul,hs,Nat.cast_pow,mul_one]
  have h₂ : (∑ p∈insert 1 S,(weight k p)^2)=2*s := by
    rw [sum_insert he,hw',sum_congr rfl (show ∀ p∈S, (weight k p)^2=(1:ℝ) from
      fun p hh => by rw [hw p hh,one_pow]),sum_const,nsmul_eq_mul,hs,Nat.cast_pow,mul_one]
    exact (two_mul s).symm
  have h₁ : (∑ p∈insert 1 S, weight k p*p)≤(k:ℝ)+s*T := by
    rw [sum_insert he,hw',Nat.cast_one,mul_one]
    apply add_le_add_right
    calc
      _ ≤ ∑ _p∈S, (T:ℝ) := by
        apply sum_le_sum
        intro p hh
        rw [hw p hh,one_mul]
        exact_mod_cast (hp p hh).2.2.2
      _ = _ := by rw [sum_const,nsmul_eq_mul,hs,Nat.cast_pow]
  have hd : 0<d := by unfold d;exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have ht' : 0<t := by unfold t s;positivity
  have hh := (lower hi hin hg hk hs hp ha).trans
    (collect α (insert 1 S) (weight k) (fun p _ => weight_nonneg k p) hin ha
      (show (Module.finrank ℚ L:ℝ)=d from rfl) ht ht')
  rw [h₂] at hh
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ _ := hh
    _ ≤ 2*(d*t)*(((k:ℝ)+s*T)*height α) + d*t + (d*(2*s))*Real.log (d*t) := by
      exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h₁ (height_nonneg α)) (by positivity)) _) _
    _ = _ := by ring

end ComplexGap.Dob


end Directions.Critical
