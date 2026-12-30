module

public import Addenda.Asymptotics.Anti28Simple

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Plane
open MvPolynomial

variable {ι : Type*} {p : ι → V} {S : Finset ι} {T : ι → V → ℝ}
variable {A : Ring3} {r d n : ℕ} {F : V → ℝ}

theorem nonconstant_polar (hf : Form d F) {x y : V} (hx : F x = 0) (hy : F y ≠ 0) :
    ∃ z, fderiv ℝ F z (y-x) ≠ 0 := by
  by_contra! hh
  have hv (t : ℝ) : HasDerivAt (fun a : ℝ => F (x+a • (y-x))) 0 t := by
    have ht := hf.along (y-x) x t
    rwa [hh] at ht
  have hd : Differentiable ℝ (fun a : ℝ => F (x+a • (y-x))) :=
    fun t => (hv t).differentiableAt
  exact hy (by simpa [hx] using is_const_of_deriv_eq_zero hd (fun t => (hv t).deriv) 1 0)

theorem line_bound (hg : NoThree p) (L : V →L[ℝ] ℝ) (hv : ∃ y, L y ≠ 0)
    (hz : ∀ i∈S, L (p i) = 0) : S.card ≤ 2 := by
  by_contra! hs
  obtain ⟨y,hy⟩ := hv
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp (show 1<S.card by omega)
  obtain ⟨k,hk,hkj⟩ := exists_mem_ne (s:=S.erase i)
    (by rw [card_erase_of_mem hi]; omega) j
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  have hw : tri (p i) (p j) (p k) * L y = 0 := by
    rw [← smul_eq_mul,← map_smul,cramer (p i) (p j) (p k)]
    simp [hz i hi,hz j hj,hz k hk]
  exact (mul_ne_zero (hg i j k hij hki.symm hkj.symm) hy) hw

theorem Dense.polar_count (hd : Dense p S A d n) {y : V} {E : Finset ι}
    (hE : E ⊆ S) (hv : ∃ z, fderiv ℝ (value A) z y ≠ 0)
    (hz : ∀ i∈E, fderiv ℝ (value A) (p i) y = 0) :
    E.card ≤ d*(d-1) := by
  have hf : Form d (value A) := Form.of_rep hd.form
  obtain ⟨B,hB,hvB⟩ := (hf.polar y).represent
  obtain ⟨z,hz'⟩ := hv
  have hn : B ≠ 0 := fun he => hz' (by rw [← hvB,he,map_zero])
  have hd' := hd.deg
  have hdiv : ¬ A∣B := by
    rintro ⟨C,hc⟩
    have hne := (mul_ne_zero_iff.mp (show A*C ≠ 0 by rwa [← hc])).2
    have he := hB.totalDegree hn
    rw [hc,degree_mul hd.prime.ne_zero hne,hd.form.totalDegree hd.prime.ne_zero] at he
    omega
  by_contra! hlt
  have hc : 3≤E.card := by
    have hm := Nat.mul_le_mul hd' (show 1≤d-1 by omega)
    omega
  exact hlt.not_ge (bezout hd.general hc hd.form hB hd.prime hdiv
    (fun i hi => hd.vanish i (hE hi)) (fun i hi => (hvB _).trans (hz i hi)))

theorem Dense.some_value (hd : Dense p S A d n) : ∃ y, value A y ≠ 0 := by
  by_contra! hh
  apply hd.prime.ne_zero
  exact MvPolynomial.funext fun x => (hh x).trans (map_zero (eval x)).symm

theorem Dense.reverse (hd : Dense p S A d n) (hc : d+1 < S.card)
    {i : ι} (hi : i∈S) : ∃ z, fderiv ℝ (value A) z (p i) ≠ 0 := by
  by_contra! hh
  have hf : Form d (value A) := Form.of_rep hd.form
  have hp : Pencil (p i) d (value A) := by
    refine ⟨hf,?_⟩
    intro Y a
    have hv (t : ℝ) : HasDerivAt (fun u : ℝ => value A (Y+u • p i)) 0 t := by
      have he := hf.along (p i) Y t
      rwa [hh] at he
    have h : Differentiable ℝ (fun u : ℝ => value A (Y+u • p i)) :=
      fun t => (hv t).differentiableAt
    simpa using is_const_of_deriv_eq_zero h (fun t => (hv t).deriv) a 0
  obtain ⟨y,hy⟩ := hd.some_value
  have he := hp.count (p:=p) (S:=S.erase i) (le_trans (by decide) hd.deg) hy
    (fun j hj => hd.vanish j (mem_erase.mp hj).2)
    (fun j hj k hk hjk => hd.general _ _ _ (mem_erase.mp hj).1.symm
      (mem_erase.mp hk).1.symm hjk)
  rw [card_erase_of_mem hi] at he
  omega

theorem dense_budget (hu : d≤r+1) (hd : 3≤d) :
    d*(d-1) + r + 2 ≤ d*(3*r-1) := by
  have hv := Nat.mul_le_mul_left d (show d-1≤r by omega)
  have hw := Nat.mul_le_mul_right r (show 2≤d by omega)
  have hh := Nat.mul_le_mul_left d (show r+r≤3*r-1 by omega)
  rw [Nat.mul_add] at hh
  omega

theorem Dense.regular (hd : Dense p S A d (3*r-1)) (hu : d≤r+1) (hc : 3≤d)
    (ht : Rows p r T) (hn : ∃ i Y, T i Y≠0) :
    ∃ i∈S, (∃ Y, T i Y≠0) ∧ (∃ y, fderiv ℝ (value A) (p i) y ≠ 0) := by
  obtain ⟨j,hj⟩ := card_pos.mp ((show 0<3 by decide).trans_le hd.three)
  obtain ⟨y,hy⟩ := hd.some_value
  let Z := S.filter fun i => ∀ Y, T i Y=0
  let U := S.filter fun i => fderiv ℝ (value A) (p i) (y-p j)=0
  have hZ : Z.card ≤ r :=
    ht.zeros hd.general (by omega) hn (fun i hi => (mem_filter.mp hi).2)
  have hf : Form d (value A) := Form.of_rep hd.form
  have hU : U.card ≤ d*(d-1) := hd.polar_count (filter_subset ..)
    (nonconstant_polar hf (hd.vanish j hj) hy) (fun i hi => (mem_filter.mp hi).2)
  have hmax := (dense_budget hu hc).trans_lt hd.many
  obtain ⟨i,hi,hout⟩ := exists_mem_notMem_of_card_lt_card (s:=Z∪U) (t:=S)
    ((card_union_le Z U).trans_lt (by omega))
  have hh := not_or.mp (mt mem_union.mpr hout)
  refine ⟨i,hi,?_,y-p j,fun h => hh.2 (mem_filter.mpr ⟨hi,h⟩)⟩
  by_contra! he
  exact hh.1 (mem_filter.mpr ⟨hi,he⟩)

theorem Dense.conic [Fintype ι] (hd : Dense p S A d (3*r-1)) (hu : d≤r+1)
    (hh : HasRows p r) : d=2 := by
  obtain ⟨T,ht,hn⟩ := hh
  have hmin := hd.deg
  by_contra hne
  have hc : 3≤d := by omega
  have hmax := (dense_budget hu hc).trans_lt hd.many
  obtain ⟨i,hi,⟨Y,hY⟩,hreg⟩ := hd.regular hu hc ht hn
  let U := S.filter fun j => fderiv ℝ (value A) (p i) (p j)=0
  let W := S.filter fun j => fderiv ℝ (value A) (p j) (p i)=0
  let Z := (S.erase i).filter fun j => T i (p j)=0
  have hU : U.card ≤ 2 := line_bound hd.general _ hreg (fun j hj => (mem_filter.mp hj).2)
  have he : d+1 < S.card := by
    have hv := Nat.mul_le_mul_left d (show 1≤d-1 by omega)
    omega
  have hW : W.card ≤ d*(d-1) := hd.polar_count (filter_subset ..)
    (hd.reverse he hi) (fun j hj => (mem_filter.mp hj).2)
  have hZ : Z.card ≤ r := by
    apply Pencil.count (p:=p) (F:=T i) (q:=p i) ⟨ht.form _,ht.shift _⟩
      (by omega) hY
    · exact fun j hj => (mem_filter.mp hj).2
    exact fun j hj k hk hjk => hd.general _ _ _
      (mem_erase.mp (mem_filter.mp hj).1).1.symm
      (mem_erase.mp (mem_filter.mp hk).1).1.symm hjk
  obtain ⟨j,hj,hout⟩ := exists_mem_notMem_of_card_lt_card
    (s:=U∪W∪Z) (t:=S) ((card_union_le _ _).trans_lt (by
      have hsum := card_union_le U W
      omega))
  simp only [mem_union,not_or] at hout
  have hij : fderiv ℝ (value A) (p i) (p j) ≠ 0 :=
    fun hz => hout.1.1 (mem_filter.mpr ⟨hj,hz⟩)
  have hji : fderiv ℝ (value A) (p j) (p i) ≠ 0 :=
    fun hz => hout.1.2 (mem_filter.mpr ⟨hj,hz⟩)
  have hij' : j ≠ i := by
    intro he
    subst j
    exact hij ((Form.of_rep hd.form).self_zero (hd.vanish _ hi))
  have hz : T i (p j) ≠ 0 :=
    fun ht' => hout.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨hij',hj⟩,ht'⟩)
  exact (show ¬d≤2 by omega) (hd.chord_degree hu (by omega) ht hi hj hz hij hji)

end Plane
end Directions.Anti

