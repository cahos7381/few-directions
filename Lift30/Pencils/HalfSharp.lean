/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfModelRed

/-!
# Converse and sharpness of the five-point classification
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {d : ℕ} {w u b : ℂ} {t t' : ℂ × ℂ}

namespace Seed
variable (s : Seed v w u b d)
include s

theorem size : (pentagon w u b).card=5 := pentagon_size _ _ s.pos s.coprime s.root s.not_one

theorem determinant : v ((w*u+b)^2-(w+b*u)^2)=v (u-1) := by
  rw [sq_sub_sq,map_mul,s.levels.2.2.1,s.levels.2.2.2,one_mul]

theorem proper : (rotor w u b).Proper := by
  simp only [rotor,Form.Proper,←sq,neg_sq]
  intro he
  have hh := s.determinant
  rw [he,sub_self,map_zero] at hh
  exact (show v (u-1)≠0 by simpa using sub_ne_zero.mpr s.not_one) hh.symm

theorem mixed : (rotor w u b).Mixed := by
  simp only [Form.Mixed,rotor]
  obtain ⟨ha,hb,_⟩ := s.levels
  exact ⟨Or.inl (neg_ne_zero.mpr (fun h => by rw [h,map_zero] at ha;exact zero_ne_one ha)),
    Or.inl (fun h => by rw [h,map_zero] at hb;exact zero_ne_one hb)⟩

theorem sample : Sample (pentagon w u b) Prod.fst Prod.snd (6*d) (rotor w u b) := by
  refine ⟨?_,?_,fun _ h => (s.rooted h).1,fun _ h => (s.rooted h).2,
    s.proper,s.mixed,fun _ h => s.holds h⟩
  · intro t ht t' ht' he
    exact Prod.ext he (s.proper.unique (s.holds ht) (by rw [he];exact s.holds ht'))
  intro t ht t' ht' he
  exact Prod.ext (s.proper.inject (s.holds ht) (by rw [he];exact s.holds ht')) he

theorem expands : Expands v (pentagon w u b) Prod.fst Prod.snd := by
  intro t ht
  have hp : 0<v (u-1) := pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr s.not_one)
  refine ⟨v (u-1),hp,s.close,fun t' ht' => ?_⟩
  have h₁ := s.holds ht
  have h₂ := s.holds ht'
  simp only [rotor,Form.Holds] at h₁ h₂
  have he : ((w*u+b)^2-(w+b*u)^2)*(t.1-t'.1)=
      (-(w+b*u)*t.1+(w*u+b))*(-(w+b*u)*t'.1+(w*u+b))*(t.2-t'.2) := by
    linear_combination -(-(w+b*u)*t'.1+(w*u+b))*h₁ + (-(w+b*u)*t.1+(w*u+b))*h₂
  have hv := congrArg v he
  rw [map_mul,map_mul,map_mul,s.determinant,s.den ht,s.den ht',mul_assoc] at hv
  exact mul_left_cancel₀ hp.ne' hv

end Seed

theorem sharp : ∃ (V : ValuationSubring ℂ) (T : Finset (ℂ × ℂ)) (F : Form),
    T.card=5 ∧ Sample T Prod.fst Prod.snd 30 F ∧ Expands V.valuation T Prod.fst Prod.snd := by
  obtain ⟨V,hv⟩ := fifth_place
  have hu := Complex.isPrimitiveRoot_exp 5 (by decide)
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  generalize Complex.exp _=u at hu
  generalize Complex.exp _=w at hw
  have h : Seed V.valuation w u u 5 :=
    ⟨hw,by decide,by decide,(mem_roots (by decide)).mpr hu.pow_eq_one,hu.ne_one (by decide),
      fifth_close hv hu,Or.inl rfl⟩
  exact ⟨V,pentagon w u u,rotor w u u,h.size,h.sample,h.expands⟩

end Residue
end HalfFan

end Directions.BandGap.Lift

