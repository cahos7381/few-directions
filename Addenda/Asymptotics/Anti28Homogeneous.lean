module

public import Addenda.Asymptotics.Anti28Construct
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open MvPolynomial

abbrev Ring3 := MvPolynomial (Fin 3) ℝ
abbrev HSpace (d : ℕ) := homogeneousSubmodule (Fin 3) ℝ d

variable {r d : ℕ} {f : V → ℝ} {P : Ring3}

theorem linear_eval (L : V →L[ℝ] ℝ) :
    ∃ P : Ring3, IsHomogeneous P 1 ∧ ∀ x, eval x P = L x := by
  refine ⟨∑ i, C (L (Pi.single i 1)) * X i,
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _),?_⟩
  intro x
  rw [map_sum]
  have hh : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    conv_lhs => rw [← univ_sum_single x]
    apply sum_congr rfl
    intro i _
    simpa using (Pi.single_smul' i (x i) (1:ℝ))
  conv_rhs => rw [hh,map_sum]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

theorem Form.represent (h : Form r f) :
    ∃ P : Ring3, IsHomogeneous P r ∧ ∀ x, eval x P = f x := by
  induction h with
  | zero r => exact ⟨0,(HSpace r).zero_mem,by simp⟩
  | constant c => exact ⟨C c,isHomogeneous_C _ _,by simp⟩
  | add ha hb iha ihb =>
    obtain ⟨A,hA,h⟩ := iha
    obtain ⟨B,hB,k⟩ := ihb
    exact ⟨A+B,hA.add hB,fun x => by simp [h,k]⟩
  | smul c ha ih =>
    obtain ⟨A,hA,h⟩ := ih
    exact ⟨C c*A,hA.C_mul c,fun x => by simp [h]⟩
  | step ha L ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,k⟩ := linear_eval L
    exact ⟨A*B,hA.mul hB,fun x => by simp [h,k]⟩

def monomials (r : ℕ) := (univ : Finset (Fin 3)).finsuppAntidiag r

theorem mono_iff (m : Fin 3 →₀ ℕ) : m∈monomials r ↔ Finsupp.degree m = r := by
  have he : ∑ i ∈ m.support, m i = ∑ i, m i :=
    Finsupp.sum_fintype m (fun _ n => n) (fun _ => rfl)
  simp [monomials,mem_finsuppAntidiag,Finsupp.degree_apply,he]

theorem homo_support (h : IsHomogeneous P r) {m} (hm : m∈P.support) :
    m∈monomials r := by
  rw [mono_iff,Finsupp.degree_apply]
  exact (h.degree_eq_sum_deg_support hm).symm

theorem Form.of_rep (h : IsHomogeneous P r) : Form r (fun x => eval x P) := by
  have he : (fun x => eval x P) =
      (fun x => ∑ m∈P.support, eval x (monomial m (P.coeff m))) := by
    funext x
    rw [← map_sum,support_sum_monomial_coeff]
  rw [he]
  refine Form.sum (f:=fun m x => eval x (monomial m (P.coeff m))) ?_
  intro m hm
  have hd : m 0 + m 1 + m 2 = r := by
    have hv := (mem_finsuppAntidiag.mp (homo_support h hm)).1
    simpa only [Fin.sum_univ_three] using hv
  rw [← hd]
  have hv := (((Form.coord 0).pow (m 0)).mul ((Form.coord 1).pow (m 1))).mul
    ((Form.coord 2).pow (m 2))
  have he' (x : V) : eval x (monomial m (P.coeff m)) =
      P.coeff m * (x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2) := by
    rw [eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_three]
    intro i
    simp
  simp only [he']
  exact hv.smul _

def entries (r : ℕ) : ↥(HSpace r) →ₗ[ℝ] (↥(monomials r) → ℝ) where
  toFun F i := F.val.coeff i
  map_add' A B := by funext i; simp
  map_smul' c A := by funext i; simp

theorem entries_bijective (r : ℕ) : Function.Bijective (entries r) := by
  constructor
  · intro A B h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    by_cases hm : m∈monomials r
    · exact congrFun h ⟨m,hm⟩
    have ha : m ∉ A.val.support := fun he => hm (homo_support A.property he)
    have hb : m ∉ B.val.support := fun he => hm (homo_support B.property he)
    simpa only [notMem_support_iff] using
      (notMem_support_iff.mp ha).trans (notMem_support_iff.mp hb).symm
  intro w
  let P : Ring3 := ∑ i : ↥(monomials r), monomial i.val (w i)
  have hp : P.IsHomogeneous r :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ((mono_iff _).mp i.property)
  refine ⟨⟨P,hp⟩,?_⟩
  funext i
  change P.coeff i.val = w i
  simp [P,coeff_monomial]

theorem rank_formula (r : ℕ) :
    Module.finrank ℝ ↥(HSpace r) = (r+2).choose 2 := by
  rw [(LinearEquiv.ofBijective _ (entries_bijective r)).finrank_eq,
    Module.finrank_pi,Fintype.card_coe,monomials,card_finsuppAntidiag_nat_eq_choose,
    card_univ,Fintype.card_fin,show 3+r-1=r+2 by omega,Nat.choose_symm_add]

end Directions.Anti

