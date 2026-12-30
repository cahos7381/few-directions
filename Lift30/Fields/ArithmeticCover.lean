/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticMulti
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial growth of the quotient set at bounded doubling
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

variable {G : Type*} [CommGroup G] [DecidableEq G] {U V : Finset G} {u₀ : G}

theorem pow_split (x : G) (U : Finset G) (hu : u₀∈(insert x U)^n) :
    ∃ i≤n, ∃ v∈U^(n-i), x^i*v=u₀ := by
  induction n generalizing u₀ with
  | zero =>
    rw [pow_zero,mem_one] at hu
    exact ⟨0,le_rfl,1,by simp,by simpa using hu.symm⟩
  | succ n ih =>
    rw [pow_succ] at hu
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hu
    obtain ⟨i,hi,v,hv,rfl⟩ := ih ha
    rcases mem_insert.mp hb with e|hb
    · subst b
      refine ⟨i+1,by omega,v,by simpa using hv,?_⟩
      rw [pow_succ,mul_right_comm]
    exact ⟨i,by omega,v*b,by rw [show n+1-i=(n-i)+1 by omega,pow_succ];exact mul_mem_mul hv hb,
      (mul_assoc ..).symm⟩

theorem pow_poly (U : Finset G) (n : ℕ) : (U^n).card≤(n+1)^U.card := by
  induction U using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => simp [pow_succ]
  | @insert a U ha ih =>
    let S := fun i => (U^(n-i)).image (a^i*·)
    have hs : (insert a U)^n ⊆ (range (n+1)).biUnion S := by
      intro y hy
      obtain ⟨i,hi,v,hv,rfl⟩ := pow_split a U hy
      exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image_of_mem _ hv⟩
    have hl := (card_le_card hs).trans card_biUnion_le
    refine hl.trans ?_
    have hu (i : ℕ) (_ : i∈range (n+1)) : (S i).card≤(n+1)^U.card :=
      card_image_le.trans ((ih (n-i)).trans (Nat.pow_le_pow_left (by omega) _))
    have ht := sum_le_sum hu
    rwa [sum_const,smul_eq_mul,card_range,mul_comm,←pow_succ,←card_insert_of_notMem ha] at ht

theorem covered_pow (hs : U*U⊆V*U) (n : ℕ) : U^(n+1)⊆V^n*U := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      U^(n+1+1) = U^(n+1)*U := pow_succ _ _
      _ ⊆ (V^n*U)*U := mul_subset_mul ih Subset.rfl
      _ = V^n*(U*U) := mul_assoc ..
      _ ⊆ V^n*(V*U) := mul_subset_mul Subset.rfl hs
      _ = V^(n+1)*U := by rw [pow_succ,←mul_assoc]

open scoped NNRat

theorem pluennecke (hu : U.Nonempty) (hb : (U*U).card≤4*U.card) (p q : ℕ) :
    (U^p / U^q).card ≤ 4^(p+q)*U.card := by
  have hv : ((U*U).card:ℚ≥0)/U.card≤4 := by
    apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hu)).mpr
    exact_mod_cast hb
  have hi := pluennecke_ruzsa_inequality_pow_div_pow_mul hu U p q
  have he := hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity) hv (p+q)) (by positivity))
  exact_mod_cast he

theorem cover (hu : U.Nonempty) (hb : (U*U).card≤4*U.card) :
    ∃ V : Finset G, V.card≤1024 ∧ (U/U)*(U/U)⊆V*(U/U) := by
  have hc : ((U/U)*(U/U))*U ⊆ U^3/U^2 := by
    intro x hx
    obtain ⟨z,hz,c,hc,rfl⟩ := mem_mul.mp hx
    obtain ⟨x',hx',y,hy,rfl⟩ := mem_mul.mp hz
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_div.mp hx'
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_div.mp hy
    rw [div_mul_div_comm,div_mul_eq_mul_div,pow_succ U 2,pow_two]
    exact mem_div.mpr ⟨_,mul_mem_mul (mul_mem_mul ha hu') hc,_,mul_mem_mul hb' hv,rfl⟩
  have ht := (card_le_card hc).trans (pluennecke hu hb 3 2)
  norm_num at ht
  obtain ⟨V,_,hv,hs⟩ := ruzsa_covering_mul (A:=(U/U)*(U/U)) (K:=1024) hu (by exact_mod_cast ht)
  exact ⟨V,by exact_mod_cast hv,hs⟩

set_option exponentiation.threshold 1024 in
theorem growth (hu : U.Nonempty) (hb : (U*U).card≤4*U.card) (n : ℕ) :
    ((U/U)^(n+1)).card ≤ (n+1)^1024 * (U/U).card := by
  obtain ⟨V,hv,hs⟩ := cover hu hb
  exact ((card_le_card (covered_pow hs n)).trans card_mul_le).trans (Nat.mul_le_mul_right _
    ((pow_poly _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hv)))

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
