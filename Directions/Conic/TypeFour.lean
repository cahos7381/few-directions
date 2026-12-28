module

public import Directions.Conic.TypeConjugate

/-!
# The stabilizer of the two equal runs has order four
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


open Symmetry

theorem two_values (hz : z≠0) :
    rotation z≠rotation (-z) ∧ reflection z≠reflection (-z) := by
  have he : z≠-z := by
    intro h
    apply hz
    linear_combination (norm:=ring) (1/2 : ℂ)*h
  constructor <;> intro h <;> apply he <;>
    simpa only [rotation_apply hz,rotation_apply (neg_ne_zero.mpr hz),
      reflection_apply hz,reflection_apply (neg_ne_zero.mpr hz),map_one,mul_one] using
      congrArg (fun F : PlaneMap => F 1) h

theorem four (hz : z≠0) :
    ({rotation 1,rotation (-1),reflection z,reflection (-z)} : Set PlaneMap).ncard=4 := by
  have ho : (-1:ℂ)≠0 := neg_ne_zero.mpr one_ne_zero
  have ha : rotation 1∉({rotation (-1),reflection z,reflection (-z)} : Set PlaneMap) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact fun h => distinct_motion one_ne_zero (neg_ne_zero.mpr hz) ((h.resolve_left (two_values one_ne_zero).1).resolve_left
      (distinct_motion one_ne_zero hz))
  have hb : rotation (-1)∉({reflection z,reflection (-z)} : Set PlaneMap) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact fun h => distinct_motion ho (neg_ne_zero.mpr hz) (h.resolve_left (distinct_motion ho hz))
  rw [Set.ncard_insert_of_notMem ha,Set.ncard_insert_of_notMem hb,Set.ncard_pair (two_values hz).2]

theorem four_actions (hq : 3≤q) (hg : ‖g‖=1) (hd : Distinct (g^2) (2*q-1)) :
    automorphisms (twinSet g (-1) q q)=
      {rotation 1,rotation (-1),reflection (g^(q-1)),reflection (-(g^(q-1)))} := by
  ext F
  change (twinSet g (-1) q q).image F=twinSet g (-1) q q ↔ _
  rw [twin_motion hq hg hd,←pow_mul,mul_comm 2,pow_mul]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨z,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z^2=(1:ℂ)^2 by rwa [one_pow]) with h|h
      · exact .inl (by rw [h])
      exact .inr (.inl (by rw [h]))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact .inr (.inr (.inl (by rw [h])))
    exact .inr (.inr (.inr (by rw [h])))
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨_,.inl ⟨rfl,one_pow _⟩⟩
  · exact ⟨_,.inl ⟨rfl,by simp⟩⟩
  · exact ⟨_,.inr ⟨rfl,rfl⟩⟩
  exact ⟨_,.inr ⟨rfl,neg_sq _⟩⟩

end Turn.Shapes

end Directions
