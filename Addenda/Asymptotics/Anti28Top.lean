module

public import Addenda.Asymptotics.Anti28Homogeneous

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open MvPolynomial

namespace Plane

variable {A B C : Ring3} {r d : ℕ}

def lead (A : Ring3) : Ring3 := homogeneousComponent A.totalDegree A

theorem lead_form (A : Ring3) : IsHomogeneous (lead A) A.totalDegree :=
  homogeneousComponent_mem _ _

theorem lead_eq (h : A.IsHomogeneous d) (hn : A ≠ 0) : lead A = A := by
  rw [lead,h.totalDegree hn,homogeneousComponent_eq_self h]

theorem lead_ne (h : A ≠ 0) : lead A ≠ 0 := by
  obtain ⟨m,hm,hd⟩ := exists_mem_eq_sup A.support (support_nonempty.mpr h)
    (fun m => m.sum (fun _ e => e))
  have he : Finsupp.degree m = A.totalDegree := hd.symm
  intro hn
  have hz := congrArg (fun P : Ring3 => P.coeff m) hn
  rw [lead,coeff_homogeneousComponent,ite_eq_left he] at hz
  exact (mem_support_iff.mp hm) hz

theorem high_mul (A B : Ring3) :
    homogeneousComponent (A.totalDegree+B.totalDegree) (A*B) = lead A * lead B := by
  generalize hd : A.totalDegree = d
  generalize he : B.totalDegree = e
  have hh : A*B =
      ∑ i∈range (d+1), ∑ j∈range (e+1),
        (homogeneousComponent i A)*(homogeneousComponent j B) := by
    rw [← hd,← he]
    simp only [← mul_sum,← sum_mul,sum_homogeneousComponent]
  have hv (i j : ℕ) : homogeneousComponent (d+e)
      (homogeneousComponent i A * homogeneousComponent j B) =
      if d+e=i+j then homogeneousComponent i A * homogeneousComponent j B else 0 :=
    homogeneousComponent_of_mem (IsHomogeneous.mul
      (homogeneousComponent_mem i A) (homogeneousComponent_mem j B))
  rw [hh,map_sum]
  simp only [map_sum,hv]
  rw [sum_eq_single_of_mem d (by simp)]
  · rw [sum_eq_single_of_mem e (by simp)]
    · simp [lead,hd,he]
    intro j hj hne
    simp [hne.symm]
  intro i hi hne
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hi hj
  exact ite_eq_right (by omega)

theorem degree_mul (ha : A ≠ 0) (hb : B ≠ 0) :
    (A*B).totalDegree = A.totalDegree + B.totalDegree := by
  apply Nat.le_antisymm (totalDegree_mul ..)
  by_contra! hn
  exact mul_ne_zero (lead_ne ha) (lead_ne hb)
    ((high_mul A B).symm.trans (homogeneousComponent_eq_zero _ _ hn))

theorem lead_mul (ha : A ≠ 0) (hb : B ≠ 0) : lead (A*B) = lead A*lead B := by
  rw [lead,degree_mul ha hb,high_mul]

theorem degree_pos (ha : A ≠ 0) (hu : ¬ IsUnit A) : 0 < A.totalDegree := by
  by_contra! hn
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have hc : A.coeff 0 ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact ha he
  exact hu (isUnit_iff_totalDegree_of_isReduced.mpr
    ⟨isUnit_iff_ne_zero.mpr hc,Nat.eq_zero_of_le_zero hn⟩)

theorem factor (h : A.IsHomogeneous d) (ha : A ≠ 0) (hd : 0<d) (hp : ¬Prime A) :
    ∃ b c : ℕ, 0<b ∧ 0<c ∧ d=b+c ∧
    ∃ B C : Ring3, B.IsHomogeneous b ∧ C.IsHomogeneous c ∧ A=B*C := by
  have hn : ¬ IsUnit A := by
    intro he
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp he).2
    rw [h.totalDegree ha] at hz
    omega
  have he : ∃ B C, A=B*C ∧ ¬ IsUnit B ∧ ¬ IsUnit C := by
    by_contra! hh
    apply hp
    apply Irreducible.prime
    exact ⟨hn,fun B C hbc => or_iff_not_imp_left.mpr (hh B C hbc)⟩
  obtain ⟨B,C,hbc,hb,hc⟩ := he
  obtain ⟨hb',hc'⟩ := mul_ne_zero_iff.mp (show B*C ≠ 0 by rwa [← hbc])
  refine ⟨B.totalDegree,C.totalDegree,degree_pos hb' hb,degree_pos hc' hc,?_,
    lead B,lead C,lead_form B,lead_form C,?_⟩
  · rw [← h.totalDegree ha,hbc,degree_mul hb' hc']
  rw [← lead_mul hb' hc',← hbc,lead_eq h ha]

theorem quotient (ha : A.IsHomogeneous d) (hn : A ≠ 0)
    (hb : B.IsHomogeneous (d+r)) (hd : A ∣ B) :
    ∃ C : Ring3, C.IsHomogeneous r ∧ B = A*C := by
  obtain ⟨C,rfl⟩ := hd
  by_cases hc : C=0
  · exact ⟨0,(HSpace r).zero_mem,by rw [hc]⟩
  have hn' := mul_ne_zero hn hc
  have he := hb.totalDegree hn'
  rw [degree_mul hn hc,ha.totalDegree hn] at he
  refine ⟨lead C,?_,?_⟩
  · rw [← Nat.add_left_cancel he]
    exact lead_form _
  have hh := lead_eq hb hn'
  rw [lead_mul hn hc,lead_eq ha hn] at hh
  exact hh.symm

end Plane
end Directions.Anti

