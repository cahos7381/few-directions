/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryOrbitCount

/-!
# The ten inequivalent pole radii
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

namespace Census

abbrev Index := Fin 5 × Bool

def lengthRep (w : ℂ) (i : Index) : ℂ :=
  if i.2 then (Fu.radius w i.1)⁻¹ else Fu.radius w i.1

variable {w p : ℂ} {i j : Index}

theorem length_real (hw : IsPrimitiveRoot w 60) (i : Index) : Fu.RealPole (lengthRep w i) := by
  have hr := Fu.radius_real hw i.1
  unfold lengthRep
  split
  · exact ⟨by rw [map_inv₀,hr.real],inv_ne_zero hr.nz,by rw [norm_inv,Ne,inv_eq_one];exact hr.off⟩
  exact hr

theorem length_companion (hw : IsPrimitiveRoot w 60) (i : Index) :
    Fu.Companion (lengthRep w i) (Fu.radius w i.1) := by
  unfold lengthRep
  split
  · exact Or.inr (by rw [←mul_pow,inv_mul_cancel₀ (Fu.radius_real hw i.1).nz,one_pow])
  exact Or.inl rfl

theorem companion_index (hw : IsPrimitiveRoot w 60) {a b : Fin 5} (hr : conj p = p)
    (ha : Fu.Companion p (Fu.radius w a)) (hb : Fu.Companion p (Fu.radius w b)) : a = b := by
  have hr' (i : Fin 5) (hi : Fu.Companion p (Fu.radius w i)) :
      Fu.Rotated (Fu.model w i) (Fu.ends 60 p) := by
    obtain ⟨s,hs,he⟩ := Fu.companion_shape hw (by decide) (by decide)
      (Fu.model_roots hw i) hr hi
    exact ⟨s,hs.ne,he⟩
  exact (Fu.projective_iff hw).mp (((hr' a ha).trans (hr' b hb).symm).projective)

theorem inverse_length_ne {z : ℂ} (hz : z ≠ 0) (ho : ‖z‖ ≠ 1) : ‖z⁻¹‖ ≠ ‖z‖ := by
  intro h
  rw [norm_inv] at h
  have he := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  rw [h,←sq] at he
  exact ho ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : 2 ≠ 0)).mp he)

theorem length_injective (hw : IsPrimitiveRoot w 60) :
    Function.Injective (fun i => ‖lengthRep w i‖) := by
  intro i j he
  change ‖lengthRep w i‖ = ‖lengthRep w j‖ at he
  have hs (k : Index) : (lengthRep w k)^2 = ((‖lengthRep w k‖^2:ℝ):ℂ) := by
    rw [← normSq_eq_norm_sq,← mul_conj,(length_real hw k).real,sq]
  have he' : (lengthRep w i)^2 = (lengthRep w j)^2 := by rw [hs i,hs j,he]
  have ht : Fu.Companion (lengthRep w i) (Fu.radius w j.1) := by
    rw [Fu.Companion,he']
    exact length_companion hw j
  have hj := companion_index hw (length_real hw i).real (length_companion hw i) ht
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change a=c at hj
  subst c
  have hr := Fu.radius_real hw a
  cases b <;> cases d
  · rfl
  · exact (inverse_length_ne hr.nz hr.off he.symm).elim
  · exact (inverse_length_ne hr.nz hr.off he).elim
  rfl

theorem represents {a : Fin 5}
    (ha : Fu.Companion p (Fu.radius w a)) :
    ∃ i : Index, i.1=a ∧ (p=lengthRep w i ∨ p= -lengthRep w i) := by
  rcases ha with h|h
  · exact ⟨(a,false),rfl,sq_eq_sq_iff_eq_or_eq_neg.mp h⟩
  refine ⟨(a,true),rfl,sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  change p^2=((Fu.radius w a)⁻¹)^2
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left h

theorem length_primary (hw : IsPrimitiveRoot w 60) (hi : i.1 = 0) : Fu.Golden (lengthRep w i) := by
  have hp : Fu.Golden (Fu.radius w i.1) := by rw [hi];exact Fu.primary_golden hw
  unfold lengthRep
  split
  · unfold Fu.Golden at hp ⊢
    have hn := (Fu.radius_real hw i.1).nz
    field_simp
    linear_combination hp
  exact hp

theorem length_secondary (hw : IsPrimitiveRoot w 60) (hi : i.1 ≠ 0) :
    Fu.Secondary (lengthRep w i) := by
  have hp : Fu.Secondary (Fu.radius w i.1) := by
    have hz := hw.pow_of_coprime _ (Fu.phase_coprime i.1)
    refine ⟨_,Fu.phase_eight hz,Or.inl ?_⟩
    rw [Fu.radius,ite_eq_right hi]
    exact Fu.shifted_square hz
  unfold lengthRep
  split
  · exact Fu.Secondary.inv (inv_ne_zero (Fu.radius_real hw i.1).nz) (by rwa [inv_inv])
  exact hp

end Census


end Wheel

end Directions.BandGap.Lift

