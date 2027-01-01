/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase
public import Lehmer31.Weights.MassMonic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Binary coincidences in the complex plane. -/

open Polynomial MeasureGrowth

variable {n : ℕ}

def value (q : ℂ) (b : Bits n) := binarySum (fun i => q^i.val) b

theorem mem_two {q x : ℂ} : x ∈ digits 2 q (n+1) ↔
    ∃ y∈digits 2 q n, x=q*y ∨ x=1+q*y := by
  rw [digit_mem]
  constructor
  · rintro ⟨i,hi,y,hy,rfl⟩
    refine ⟨y,hy,?_⟩
    interval_cases i <;> simp
  rintro ⟨y,hy,(rfl|rfl)⟩
  · exact ⟨0,by decide,y,hy,by simp⟩
  exact ⟨1,by decide,y,hy,by simp⟩

theorem value_mem (q : ℂ) (b : Bits n) : value q b ∈ digits 2 q n := by
  induction n with
  | zero => simp [value,binarySum,digits]
  | succ n ih =>
    refine mem_two.mpr ⟨_,ih (fun i => b i.succ),?_⟩
    simp only [value,binarySum,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,
      pow_succ' q,mul_sum,mul_ite,mul_zero]
    cases b 0 <;> simp

theorem aeval_complex (q : ℂ) (b : Bits n) : aeval q (wordPolynomial b) = value q b := by
  unfold wordPolynomial value binarySum
  rw [_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  cases b i <;> simp

theorem integral_collision {q : ℂ} {b c : Bits n} (hne : b≠c)
    (h : value q b = value q c) : IsIntegral ℤ q := by
  let s := univ.filter fun i => b i≠c i
  have hn : s.Nonempty := by
    by_contra hh
    apply hne
    funext i
    by_contra h₀
    exact hh ⟨i,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  let i := s.max' hn
  have hn' : b i ≠ c i := (mem_filter.mp (s.max'_mem hn)).2
  have ht (j : Fin n) (hj : i<j) : b j=c j := by
    by_contra hh
    exact (not_lt_of_ge (s.le_max' j (mem_filter.mpr ⟨mem_univ _,hh⟩))) hj
  cases hb : b i with
  | true =>
    have hc : c i=false := by cases he : c i <;> simp_all only [ne_eq,not_true_eq_false]
    exact ⟨_,monic_word_difference hb hc ht,by rw [← aeval_def,_root_.map_sub,aeval_complex,aeval_complex,h,sub_self]⟩
  | false =>
    have hc : c i=true := by cases he : c i <;> simp_all only [ne_eq,not_true_eq_false]
    exact ⟨_,monic_word_difference hc hb (fun j hj => (ht j hj).symm),
      by rw [← aeval_def,_root_.map_sub,aeval_complex,aeval_complex,h,sub_self]⟩

theorem transfer {q : ℂ} (hi : IsIntegral ℤ q) :
    Admits ((minpoly ℤ q).map (algebraMap ℤ ℂ)) (mass q ^ 2) := by
  let p := (minpoly ℤ q).map (algebraMap ℤ ℂ)
  have hh := list_expansion p.roots
  have hs : p.Splits := IsAlgClosed.splits p
  have hm : p.Monic := (minpoly.monic hi).map (algebraMap ℤ ℂ)
  rw [←hs.eq_prod_roots_of_monic hm] at hh
  exact hh

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ} (D : Expansion V m)

theorem preserve {q : ℂ} (hi : IsIntegral ℤ q)
    (hD : aeval D.T ((minpoly ℤ q).map (algebraMap ℤ ℂ)) = 0)
    (u : V) {b c : Bits n} (h : value q b = value q c) : D.sample u b = D.sample u c := by
  have hz : aeval q (wordPolynomial b - wordPolynomial c) = 0 := by
    rw [_root_.map_sub,aeval_complex,aeval_complex,h,sub_self]
  have hd := Polynomial.map_dvd (algebraMap ℤ ℂ) (minpoly.isIntegrallyClosed_dvd hi hz)
  have he := _root_.map_dvd (aeval D.T) hd
  rw [hD,zero_dvd_iff,Polynomial.map_sub,_root_.map_sub,sub_eq_zero] at he
  rw [←D.aeval_sample,←D.aeval_sample,he]

end ComplexGap

end Directions.Critical
