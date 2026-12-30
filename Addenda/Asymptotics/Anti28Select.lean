module

public import Addenda.Asymptotics.Anti28Bezout

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open MvPolynomial
namespace Plane

variable {ι : Type*} {p : ι → V} {S : Finset ι}
variable {d n : ℕ} {A : Ring3}

/-- Choose a prime homogeneous component by induction on the degree.
The density threshold is linear in the degree of a component. -/
theorem prime_component (ha : A.IsHomogeneous d) (hn : A ≠ 0)
    (hz : ∀ i∈S, eval (p i) A=0) (hs : d*n < S.card) :
    ∃ (b : ℕ) (B : Ring3) (U : Finset ι), 0<b ∧ b≤d ∧ U ⊆ S ∧ Prime B ∧
      B.IsHomogeneous b ∧ (∀ i∈U, eval (p i) B = 0) ∧ b*n < U.card := by
  induction d using Nat.strong_induction_on generalizing S A with
  | ind d ih =>
    have hd : 0 < d := by
      by_contra! h
      have he := totalDegree_eq_zero_iff_eq_C.mp
        ((ha.totalDegree hn).trans (Nat.eq_zero_of_le_zero h))
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
      have ht := hz _ hi
      rw [he,eval_C] at ht
      exact hn (by rw [he,ht,map_zero])
    by_cases hp : Prime A
    · exact ⟨d,A,S,hd,le_rfl,Subset.rfl,hp,ha,hz,hs⟩
    obtain ⟨b,c,hb,hc,hbc,B,C,hB,hC,he⟩ := factor ha hn hd hp
    let T := S.filter fun i => eval (p i) B = 0
    let U := S.filter fun i => eval (p i) C = 0
    have ht : S ⊆ T ∪ U := by
      intro i hi
      have he' := hz i hi
      rw [he,map_mul] at he'
      exact mem_union.mpr ((mul_eq_zero.mp he').imp
        (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hm := (card_le_card ht).trans (card_union_le T U)
    rw [hbc,add_mul] at hs
    have hne := mul_ne_zero_iff.mp (show B*C ≠ 0 by rwa [←he])
    by_cases h₁ : b*n < T.card
    · obtain ⟨a,P,V,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
        ih b (by omega) hB hne.1 (fun i hi => (mem_filter.mp hi).2) h₁
      exact ⟨a,P,V,h₁,by omega,h₃.trans (filter_subset ..),h₄,h₅,h₆,h₇⟩
    obtain ⟨a,P,V,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
      ih c (by omega) hC hne.2 (fun i hi => (mem_filter.mp hi).2)
        (show c*n<U.card by omega)
    exact ⟨a,P,V,h₁,by omega,h₃.trans (filter_subset ..),h₄,h₅,h₆,h₇⟩

theorem as_linear {f : V → ℝ} (hf : Form 1 f) (X : V) : f X = fderiv ℝ f 0 X := by
  have hh := hf.along X 0 0
  simp only [zero_add,hf.homogeneous,pow_one,zero_smul] at hh
  have ht := (hasDerivAt_id' (0:ℝ)).mul_const (f X)
  rw [one_mul] at ht
  exact ht.unique hh

theorem large_degree (hg : NoThree p) (hs : 3≤S.card) (hd : 0<d)
    (ha : A.IsHomogeneous d) (hn : A ≠ 0)
    (hz : ∀ i∈S, eval (p i) A=0) : 2≤d := by
  by_contra! h
  have he : d=1 := by omega
  subst d
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp (show 1<S.card by omega)
  have hc : 1 < (S.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨k,hk,hkj⟩ := exists_mem_ne hc j
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  let f := fun X => eval X A
  let L := fderiv ℝ f 0
  have heq : ∀ X, f X = L X := as_linear (Form.of_rep ha)
  have hv (l : ι) (hl : l ∈ S) : L (p l)=0 := (heq _).symm.trans (hz _ hl)
  apply hn
  apply MvPolynomial.funext
  intro X
  rw [map_zero]
  change f X = 0
  have hw : tri (p i) (p j) (p k) * L X = 0 := by
    rw [← smul_eq_mul,← map_smul,cramer (p i) (p j) (p k)]
    simp [hv i hi,hv j hj,hv k hk]
  rw [heq]
  exact (mul_eq_zero.mp hw).resolve_left (hg _ _ _ hij hki.symm hkj.symm)

structure Dense (p : ι → V) (S : Finset ι) (A : Ring3) (d n : ℕ) : Prop where
  general : NoThree p
  deg : 2 ≤ d
  form : A.IsHomogeneous d
  prime : Prime A
  vanish : ∀ i∈S, eval (p i) A = 0
  many : d*n<S.card
  three : 3 ≤ S.card

theorem select [Fintype ι] (hg : NoThree p) (hh : HasCurve p d)
    (hN : d*n < Fintype.card ι) (hl : 2≤n) :
    ∃ (b : ℕ) (B : Ring3) (U : Finset ι), b≤d ∧ Dense p U B b n := by
  obtain ⟨f,hf,hv,X,hX⟩ := hh
  obtain ⟨A,ha,he⟩ := hf.represent
  have hn : A≠0 := fun h => hX (by rw [← he,h,map_zero])
  obtain ⟨b,B,U,hb,hd,_,hp,hB,hz,hu⟩ := prime_component ha hn
    (p:=p) (S:=univ) (fun i _ => (he _).trans (hv i)) (by rwa [card_univ])
  have ht : 3 ≤ U.card := by
    have hv := Nat.mul_le_mul_right n (show 1≤b by omega)
    rw [one_mul] at hv
    omega
  exact ⟨b,B,U,hd,hg,large_degree hg ht hb hB hp.ne_zero hz,hB,hp,hz,hu,ht⟩

theorem Dense.divide (h : Dense p S A d n) {b : ℕ} {f : V → ℝ}
    (hf : Form b f) (hb : b ≤ n) (hz : ∀ i∈S, f (p i)=0) :
    ∃ D : Ring3, ∀ x, f x = eval x A * eval x D :=
  divide_of_vanish h.general h.three h.form h.prime h.vanish hf
    ((Nat.mul_le_mul_left _ hb).trans_lt h.many) hz

end Plane
end Directions.Anti

