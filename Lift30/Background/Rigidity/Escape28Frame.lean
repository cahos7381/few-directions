module

public import Lift30.Background.Rigidity.Escape28Arithmetic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A finite list of anchors detected by the entire family of trajectories
-/

@[expose] public section
noncomputable section

open Finset Polynomial Module

namespace Directions.BandGap.Escape28.Clock

variable {K : Type*} [Field K] {x y : ℕ → K} {d : ℕ}

abbrev PolyBox (K : Type*) [Field K] (d : ℕ) :=
  (degreeLT K (d+1)) × (degreeLT K (d+1))

def nullPairs (x y : ℕ → K) (d : ℕ) (s : Finset ℕ) : Submodule K (PolyBox K d) where
  carrier := {p | ∀ i ∈ s, p.1.val.eval (x i)+y i*p.2.val.eval (x i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq i hi
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,eval_add]
    linear_combination hp i hi + hq i hi
  smul_mem' := by
    intro a p hp i hi
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,smul_eq_C_mul,
      eval_mul,eval_C]
    linear_combination a * hp i hi

theorem Regular.restrict (h : Regular x y d) :
    ∃ s : Finset ℕ, s.Nonempty ∧ Regular (fun i : s => x i) (fun i : s => y i) d := by
  classical
  let _ : FiniteDimensional K (degreeLT K (d+1)) := (degreeLTEquiv K (d+1)).symm.finiteDimensional
  let f := fun s => finrank K (nullPairs x y d s)
  have ex : ∃ n : ℕ, ∃ s : Finset ℕ, s.Nonempty ∧ f s = n := ⟨_,{0},singleton_nonempty _,rfl⟩
  obtain ⟨s,hs,hmin⟩ := Nat.find_spec ex
  refine ⟨s,hs,?_⟩
  intro P Q hp hq hzero
  have box {P : K[X]} (hp : P.natDegree ≤ d) : P ∈ degreeLT K (d+1) :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)))
  let z : PolyBox K d := (⟨P,box hp⟩,⟨Q,box hq⟩)
  have hz : z ∈ nullPairs x y d s := fun i hi => hzero ⟨i,hi⟩
  apply h P Q hp hq
  intro i
  have he : nullPairs x y d (insert i s) = nullPairs x y d s := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun _ hw j hj => hw j (mem_insert_of_mem hj)
    change f s ≤ f _
    rw [hmin]
    exact Nat.find_min' ex ⟨_,insert_nonempty _ _,rfl⟩
  have hu : z ∈ nullPairs x y d (insert i s) := he.symm ▸ hz
  exact hu i (mem_insert_self ..)

end Directions.BandGap.Escape28.Clock
