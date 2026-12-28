module

public import Directions.Reduction.VistaChord
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Homogeneous root lists and the exact chordal product formula
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


def projective (F : ℂ[X]) (k : ℕ) :=
  F.roots.map some + Multiset.replicate (k-F.natDegree) (none : Option ℂ)

def lead (F : ℂ[X]) := ‖F.leadingCoeff‖ * (F.roots.map height).prod

theorem lead_pos (hf : F ≠ 0) : 0 < lead F := by
  apply mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf))
  apply Multiset.prod_pos
  intro r hr
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hr
  exact height_pos _

theorem root_count (hk : F.natDegree ≤ k) : (projective F k).card = k := by
  rw [projective,Multiset.card_add,Multiset.card_map,Multiset.card_replicate,
    ← (IsAlgClosed.splits F).natDegree_eq_card_roots]
  omega

theorem finite_roots (T : Multiset ℂ) (t : ℂ) :
    ‖(T.map fun x => t-x).prod‖ =
       (T.map height).prod * height t ^ T.card * (T.map (chord t)).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons x T ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul,ih,pow_succ]
    have he : height x * height t * chord t x = ‖t-x‖ := by
      rw [chord,mul_comm (height x),mul_div_cancel₀]
      exact (mul_pos (height_pos _) (height_pos _)).ne'
    rw [← he];ring

theorem factorization (F : ℂ[X]) (t : ℂ) :
    ‖F.eval t‖ = lead F * height t ^ F.natDegree * (F.roots.map (chord t)).prod := by
  have h := congrArg (Polynomial.eval t) (IsAlgClosed.splits F).eq_prod_roots
  rw [eval_mul,eval_C,eval_multiset_prod,Multiset.map_map] at h
  simp only [Function.comp_def,eval_sub,eval_X,eval_C] at h
  rw [h,norm_mul,finite_roots,lead,(IsAlgClosed.splits F).natDegree_eq_card_roots]
  ring

theorem sphere (hk : F.natDegree ≤ k) (t : ℂ) :
    ‖F.eval t‖ = lead F * height t ^ k * ((projective F k).map (distTo t)).prod := by
  have hh : height t ≠ 0 := (height_pos t).ne'
  rw [projective,Multiset.map_add,Multiset.prod_add,Multiset.map_map,
    Multiset.map_replicate,Multiset.prod_replicate,distTo,div_pow,one_pow]
  change _ = _ * ((F.roots.map (chord t)).prod * (1 / height t ^ (k-F.natDegree)))
  rw [factorization]
  have ht : height t ^ k = height t ^ F.natDegree * height t ^ (k-F.natDegree) :=
    by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [ht];field_simp

end Vista

end Directions
