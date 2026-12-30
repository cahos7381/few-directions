module

public import Addenda.Counting.CensusShapes

/-!
# Totient weights of the possible orders and their subfamily of cubes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

namespace Census
variable {r s l' : ℕ} {P Q : Finset ℂ} {D : Set (Finset ℂ)}

def allowed (h : ℕ) := h.divisors \ (h/2).divisors

theorem mem_allowed (hh : 0 < h) (hv : Even h) : e ∈ allowed h ↔ Eligible h e := by
  have h₂ := even_iff_two_dvd.mp hv
  have hn : h/2 ≠ 0 := by omega
  rw [allowed,mem_sdiff,Nat.mem_divisors,Nat.mem_divisors,and_iff_left hn,
    Nat.dvd_div_iff_mul_dvd h₂,and_iff_left hh.ne']
  constructor
  · rintro ⟨hd,hn⟩
    exact (ready_iff (Nat.pos_of_dvd_of_pos hd hh)).mp (by simpa only [ready,decide_eq_true_eq] using And.intro hd hn)
  intro he
  simpa only [ready,decide_eq_true_eq] using (ready_iff he.1).mpr he

theorem totient_half (hh : 0 < h) (hv : Even h) :
    ∑ e ∈ allowed h, e.totient = h/2 := by
  have hd := Nat.divisors_subset_of_dvd hh.ne' (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hv))
  have he := sum_sdiff (f := Nat.totient) hd
  rw [Nat.sum_totient,Nat.sum_totient] at he
  unfold allowed
  rw [Nat.even_iff] at hv
  omega

theorem sub_third (hh : 0 < h) (hv : Even h) (ht : 3 ∣ h) :
    (allowed h).filter (fun e => e ∣ h/3) = allowed (h/3) := by
  have hn : 0 < h/3 := by omega
  have h₁ : Even (h/3) := by rw [Nat.even_iff] at hv ⊢;omega
  have h₃ : h=3*(h/3) := (Nat.mul_div_cancel' ht).symm
  ext e
  rw [mem_filter,mem_allowed hh hv,mem_allowed hn h₁]
  have he (hd : e ∣ h/3) : h/e = 3*((h/3)/e) := by
    rw [←Nat.mul_div_assoc _ hd,←h₃]
  constructor
  · rintro ⟨⟨hp,_,ho⟩,hd⟩
    rw [he hd,Nat.odd_iff] at ho
    exact ⟨hp,hd,by rw [Nat.odd_iff];omega⟩
  rintro ⟨hp,hd,ho⟩
  rw [Nat.odd_iff] at ho
  exact ⟨⟨hp,hd.trans (Nat.div_dvd_of_dvd ht),by rw [he hd,Nat.odd_iff];omega⟩,hd⟩


theorem thirds (hh : 0 < h) (hv : Even h) (ht : 3 ∣ h) :
    (∑ e ∈ allowed h with e ∣ h/3, e.totient) = h/6 ∧
    (∑ e ∈ allowed h with ¬ e ∣ h/3, e.totient) = h/3 := by
  have h₁ : Even (h/3) := by rw [Nat.even_iff] at hv ⊢;omega
  have hx := sum_filter_add_sum_filter_not (allowed h) (fun e => e ∣ h/3) Nat.totient
  rw [totient_half hh hv,sub_third hh hv ht,totient_half (by omega) h₁] at hx
  rw [sub_third hh hv ht,totient_half (by omega) h₁]
  rw [Nat.even_iff] at hv
  omega

def usual (h e : ℕ) := if 3 ∣ h then (if e ∣ h/3 then 9 else 5) else 1

def base (h k : ℕ) :=
  if 3 ∣ h then (if k=5 then h/3 else if k=9 then h/6 else 0)
  else (if k=1 then h/2 else 0)

def deposit (f : ℕ → ℕ) (k e : ℕ) := if f e = k then e.totient else 0

theorem baseline (hh : 0 < h) (hv : Even h) (k : ℕ) :
    ∑ e ∈ allowed h, deposit (usual h) k e = base h k := by
  unfold deposit usual base
  by_cases ht : 3 ∣ h
  · simp only [ite_eq_left ht]
    split
    next hk =>
      subst k
      simpa [sum_filter] using (thirds hh hv ht).2
    next hk =>
      split
      next hj =>
        subst k
        simpa [sum_filter] using (thirds hh hv ht).1
      next hj =>
        apply sum_eq_zero
        intro e _
        split_ifs <;> omega
  simp only [ite_eq_right ht,eq_comm (a := 1) (b := k)]
  by_cases hs : k = 1
  · subst k
    simpa using totient_half hh hv
  simp [hs]

end Census
end Deletion
end Triple

end Trace

end Directions
