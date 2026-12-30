module

public import Addenda.Configurations.PeriodRangeBrackets

/-!
# A short addition certificate forces order and rigidity on its marked residues
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}

theorem forced (hs : seed S d) (hm : marks a f S d η)
    (hg : obeys a f g c) (hn : n∈insert d S) :
    past d η g c n=(n:ℝ)*past d η g c 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 1 with h|h|h
    · have ht : n=0 := by omega
      rw [ht,extend_inside hs hs.2.1,hm.1,hg.1,Nat.cast_zero,zero_mul]
    · rw [h,Nat.cast_one,one_mul]
    obtain ⟨N,hu,J,hv,K,hz,hn',hj,hk,he⟩ := hs.2.2.2 n hn h
    have hh := mark_step hs hm hg hn hu hv hz he
    rw [ih _ hn' (mem_insert_of_mem hu),ih _ hj (mem_insert_of_mem hv),
      ih _ (show K<n by omega) (mem_insert_of_mem hz)] at hh
    have ht : (N:ℝ)+J=(n:ℝ)+K := by exact_mod_cast he
    rw [←add_mul,ht,add_mul] at hh
    exact (add_right_cancel hh).symm

theorem lock (hs : seed S d) (hm : marks a f S d η) (hg : obeys a f g c) :
    c=(d:ℝ)*past d η g c 1 := by
  have h := forced hs hm hg (mem_insert_self d S)
  simpa [past] using h

theorem vanish (hs : seed S d) (hm : marks a f S d η) (hg : obeys a f g 0) (hj : n∈S) :
    g (η n)=0 := by
  have hd : (d:ℝ)≠0 := by exact_mod_cast hs.pos.ne'
  have hw := (mul_eq_zero.mp (lock hs hm hg).symm).resolve_left hd
  have ht := forced hs hm hg (show n∈insert d S from mem_insert_of_mem hj)
  rw [extend_inside hs hj,hw,mul_zero] at ht
  exact ht

theorem locked_period [Fintype ι] (hs : seed S d) (hm : marks a f S d η) :
    d∣period a f := by
  obtain ⟨z,hz⟩ := index_tied a f
  have he := lock hs hm (integer_ties.mp hz)
  by_cases hd : 1=d
  · rw [←hd];exact one_dvd _
  rw [past,ite_eq_right hd] at he
  have hh : (d:ℤ)∣(period a f:ℤ) := ⟨z (η 1),by exact_mod_cast he⟩
  exact_mod_cast hh

end PeriodRange

end Directions
