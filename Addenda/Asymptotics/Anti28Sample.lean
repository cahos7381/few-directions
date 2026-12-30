module

public import Addenda.Asymptotics.Anti28Top

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open MvPolynomial

namespace Plane

variable {ι : Type*} {p : ι → V} {S : Finset ι} {d : ℕ}

theorem linear_separator (hg : NoThree p) (hs : 3 ≤ S.card)
    (i : ι) : ∀ j, ∃ f : V → ℝ, Form 1 f ∧ f (p i) ≠ 0 ∧ (i≠j → f (p j)=0) := by
  intro j
  obtain ⟨a,ha,hne⟩ := S.exists_mem_ne (by omega) i
  let b := if i=j then a else j
  have hbi : i≠b := by
    unfold b
    split
    · exact hne.symm
    exact ‹¬i=j›
  have hcard : 1 < (S.erase i).card := by
    by_cases hi : i∈S
    · rw [card_erase_of_mem hi]; omega
    rw [erase_eq_of_notMem hi]
    omega
  obtain ⟨k,hk,hkb⟩ := exists_mem_ne hcard b
  have hki := (mem_erase.mp hk).1
  refine ⟨fun y => tri (p k) y (p b),tri.form _ _,hg _ _ _ hki hkb hbi,?_⟩
  intro h
  simp only [show b = j by simp [b,h],tri.zero]

theorem separator (hg : NoThree p) (hs : 3 ≤ S.card) (i : ↥S) (k : ℕ) :
    ∃ f : V → ℝ, Form (k+S.card) f ∧ ∀ j : ↥S, f (p j) = if j=i then 1 else 0 := by
  choose f hf hn hz using linear_separator hg hs i.val
  let g := fun Y => (f i Y)^k * (∏ j∈S, f j Y)
  have he : g (p i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hn _)) (prod_ne_zero_iff.mpr (fun j _ => hn j))
  have hform : Form (k+S.card) g :=
    ((hf i).pow k).mul (Form.prod (fun j _ => hf j))
  refine ⟨_,hform.smul (g (p i))⁻¹,?_⟩
  intro j
  split
  · next h => rw [h,inv_mul_cancel₀ he]
  next h =>
    have hh : i.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    have hzero : ∏ k∈S, f k (p j) = 0 :=
      prod_eq_zero j.property (hz _ hh)
    simp [g,hzero]

def sample (p : ι → V) (S : Finset ι) (d : ℕ) :
    ↥(HSpace d) →ₗ[ℝ] (↥S → ℝ) where
  toFun F i := eval (p i) F.val
  map_add' F G := by funext i; simp
  map_smul' c F := by
    funext i
    simp [Algebra.smul_def]

theorem sample_onto (hg : NoThree p) (hs : 3 ≤ S.card) (k : ℕ) :
    Function.Surjective (sample p S (k+S.card)) := by
  choose f hf he using fun i => separator hg hs i k
  intro w
  have h := Form.sum (r:=k+S.card) (A:=univ)
    (f:=fun i : ↥S => fun Y => w i*f i Y) (fun i _ => (hf i).smul _)
  obtain ⟨F,hF,hv⟩ := h.represent
  refine ⟨⟨F,hF⟩,?_⟩
  funext i
  change eval (p i) F = w i
  rw [hv]
  simp [he]

theorem finite_HSpace (k : ℕ) : Module.Finite ℝ ↥(HSpace k) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg ..)

theorem rank_sample (hg : NoThree p) (hs : 3 ≤ S.card) (k : ℕ) :
    Module.finrank ℝ ↥(LinearMap.range (sample p S (k+S.card))) = S.card := by
  rw [LinearMap.range_eq_top.mpr (sample_onto hg hs k),finrank_top,
    Module.finrank_pi,Fintype.card_coe]

theorem rank_identity (a b c : ℕ) :
    Module.finrank ℝ ↥(HSpace (a+b+c)) + Module.finrank ℝ ↥(HSpace c) =
      Module.finrank ℝ ↥(HSpace (a+c)) + Module.finrank ℝ ↥(HSpace (b+c)) + a*b := by
  simp only [rank_formula]
  have hchoose (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ n 1,Nat.choose_one_right]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,
      show a+(b+1)+c+2 = (a+b+c+2)+1 by omega,
      show b+1+c+2 = (b+c+2)+1 by omega,
      hchoose,hchoose (b+c+2)]
    omega

end Plane
end Directions.Anti

