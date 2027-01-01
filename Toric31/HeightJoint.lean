/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJPhases

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

theorem positive_spectrum (hd : 1≤d) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Free.limitAt T d D) ↔
      3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧ h≤d+D)) := by
  constructor
  · rintro ⟨T,rfl,rfl,hr,hp,ht,hl⟩
    obtain ⟨hm,hh,hhm⟩ := admissible_sizes ht
    refine ⟨hm,hh,hhm,?_⟩
    by_cases hD : D=0
    · exact Or.inl hD
    rcases finite_profile ht.external hd (Nat.pos_of_ne_zero hD) hl with
      hsmall|⟨hlarge,p,hp',q,f,N,B,hc,_,rfl,hu⟩
    · exact Or.inr (Or.inl hsmall)
    have hf := ((Volume.positive_iff hc).mp
      ⟨ratio_real hr hp',ratio_positive hr hp' ht.external hp⟩).2.2
    refine Or.inr (Or.inr ⟨hlarge,?_⟩)
    simpa only [hf,Nat.totient_one,one_mul] using hu
  rintro ⟨hm,hh,hhm,rfl|⟨hs,hD⟩|⟨hg,hD⟩⟩
  · exact zero hd hm hh hhm
  · exact threshold hd hm hs hhm hD
  obtain ⟨T,hc,ht,ha,hl,hR,hP⟩ := phases hd hg hhm (by decide : 0<1)
    (by omega : 0<D) (by simpa only [one_mul] using hD)
  rw [Nat.totient_one,one_mul] at hl
  exact ⟨T,hc,ht,hR (by decide),hP rfl,ha,hl⟩

theorem positive_infinity (hd : 1≤d) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Diverges T d) ↔ d+2≤h ∧ h≤m := by
  constructor
  · rintro ⟨T,rfl,rfl,_,_,ht,hl⟩
    exact infinity_bound ht.external hd hl
  rintro ⟨hh,hhm⟩
  exact infinity hd hh hhm

end Toric.Joint

namespace RealModel.Cartesian

open Levels
open scoped Topology
variable {d : ℕ}

/-- The complete finite spectrum at a fixed number of points and distinct positive heights. -/
theorem quantized_heights (hd : 1≤d) (m h D : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=m ∧ (V.image Prod.snd).card=h ∧ Raised V ∧
      ∀ mark, Tendsto (scaleExcess V d mark) atTop (𝓝 (D:ℝ))) ↔
      3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧ h≤d+D)) := by
  simp_rw [normalized_limit hd]
  rw [←Toric.Joint.positive_spectrum hd]
  constructor
  · rintro ⟨V,hc,hg,hv,hl⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    exact ⟨_,(lift_card _).trans hc,(Free.lift_heights _).trans hg,real_lift _,hp,ha,hl⟩
  rintro ⟨T,hc,hg,hr,hp,ha,hl⟩
  obtain ⟨V,rfl⟩ := Free.cartesian_lift hr
  exact ⟨V,(lift_card _).symm.trans hc,(Free.lift_heights _).symm.trans hg,
    raised_iff.mpr ⟨hp,ha⟩,hl⟩

theorem quantized_heights_infinity (hd : 1≤d) (m h : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=m ∧ (V.image Prod.snd).card=h ∧ Raised V ∧
      ∀ mark, Tendsto (scaleExcess V d mark) atTop atTop) ↔ d+2≤h ∧ h≤m := by
  simp_rw [normalized_divergence hd]
  rw [←Toric.Joint.positive_infinity hd]
  constructor
  · rintro ⟨V,hc,hg,hv,hl⟩
    obtain ⟨hp,ha⟩ := raised_iff.mp hv
    exact ⟨_,(lift_card _).trans hc,(Free.lift_heights _).trans hg,real_lift _,hp,ha,hl⟩
  rintro ⟨T,hc,hg,hr,hp,ha,hl⟩
  obtain ⟨V,rfl⟩ := Free.cartesian_lift hr
  exact ⟨V,(lift_card _).symm.trans hc,(Free.lift_heights _).symm.trans hg,
    raised_iff.mpr ⟨hp,ha⟩,hl⟩

end RealModel.Cartesian



end ComplexGap


end Directions.Critical
