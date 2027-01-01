/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJGeneral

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

def SignedAllowed (d m h D : ℕ) : Prop :=
  3≤m ∧ 2≤h ∧ h≤m ∧
    (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧ h≤2*(d+D)))

theorem signed_criterion :
    Permitted (fun f => True → f≤2) d m h D ↔ SignedAllowed d m h D := by
  constructor
  · rintro ⟨hm,hh,hhm,hz|hs|⟨hg,f,N,hf',hf,hN,rfl,hu⟩⟩
    · exact ⟨hm,hh,hhm,Or.inl hz⟩
    · exact ⟨hm,hh,hhm,Or.inr (Or.inl hs)⟩
    have hl := Nat.le_mul_of_pos_left N (Nat.totient_pos.mpr hf)
    exact ⟨hm,hh,hhm,Or.inr (Or.inr ⟨hg,
      hu.trans (Nat.mul_le_mul (hf' trivial) (Nat.add_le_add_left hl _))⟩)⟩
  rintro ⟨hm,hh,hhm,hz|hs|⟨hg,hu⟩⟩
  · exact ⟨hm,hh,hhm,Or.inl hz⟩
  · exact ⟨hm,hh,hhm,Or.inr (Or.inl hs)⟩
  refine ⟨hm,hh,hhm,?_⟩
  by_cases hz : D=0
  · exact Or.inl hz
  exact Or.inr (Or.inr ⟨hg,2,D,fun _ => le_rfl,by decide,
    Nat.pos_of_ne_zero hz,by rw [Nat.totient_two,one_mul],hu⟩)

theorem signed_spectrum (hd : 1≤d) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ RealTemplate T ∧
      (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Free.limitAt T d D) ↔ SignedAllowed d m h D := by
  simpa only [true_implies] using
    (permitted_iff (m:=m) (h:=h) (D:=D) hd True).trans signed_criterion

end Toric.Joint

namespace RealModel.Cartesian

open Levels Fibres
open scoped Topology
variable {V : Finset (ℝ × ℝ)} {d : ℕ}

/-- The points may lie on either side of the baseline. -/
def OffLine (V : Finset (ℝ × ℝ)) : Prop :=
  (∀ z∈V,z.2≠0) ∧ ∃ p∈V, ∃ z∈V, ∃ w∈V,
    (z.1-p.1)*(w.2-p.2) ≠ (z.2-p.2)*(w.1-p.1)

theorem offline_iff : OffLine V ↔ (∀ z∈liftTemplate V,z.2≠0) ∧ ¬Flat (liftTemplate V) := by
  unfold Flat
  push Not
  constructor
  · rintro ⟨he,p,hp,z,hz,w,hw,hd⟩
    refine ⟨?_,liftPoint p,mem_image_of_mem _ hp,liftPoint z,mem_image_of_mem _ hz,
      liftPoint w,mem_image_of_mem _ hw,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact Complex.ofReal_ne_zero.mpr (he _ ha)
    unfold determinant liftPoint
    dsimp only
    exact sub_ne_zero.mpr (by exact_mod_cast hd)
  rintro ⟨he,p,hp,z,hz,w,hw,hd⟩
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  refine ⟨fun z h => Complex.ofReal_ne_zero.mp (he _ (mem_image_of_mem liftPoint h)),
    p,hp',z,hz',w,hw',?_⟩
  unfold determinant liftPoint at hd
  dsimp only at hd
  exact_mod_cast (sub_ne_zero.mp hd)

theorem signed_heights (hd : 1≤d) (m h D : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=m ∧ (V.image Prod.snd).card=h ∧ OffLine V ∧
      ∀ mark, Tendsto (scaleExcess V d mark) atTop (𝓝 (D:ℝ))) ↔
      3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧ h≤2*(d+D))) := by
  simp_rw [normalized_limit hd]
  change _ ↔ Toric.Joint.SignedAllowed d m h D
  rw [←Toric.Joint.signed_spectrum hd]
  constructor
  · rintro ⟨V,hc,hg,hv,hl⟩
    obtain ⟨he,hn⟩ := offline_iff.mp hv
    exact ⟨_,(lift_card _).trans hc,(Free.lift_heights _).trans hg,real_lift _,he,hn,hl⟩
  rintro ⟨T,hc,hg,hr,he,hn,hl⟩
  obtain ⟨V,rfl⟩ := Free.cartesian_lift hr
  exact ⟨V,(lift_card _).symm.trans hc,(Free.lift_heights _).symm.trans hg,
    offline_iff.mpr ⟨he,hn⟩,hl⟩

theorem signed_heights_infinity (hd : 1≤d) (m h : ℕ) :
    (∃ V : Finset (ℝ × ℝ), V.card=m ∧ (V.image Prod.snd).card=h ∧ OffLine V ∧
      ∀ mark, Tendsto (scaleExcess V d mark) atTop atTop) ↔ d+2≤h ∧ h≤m := by
  constructor
  · rintro ⟨V,hc,hg,hv,hl⟩
    obtain ⟨h₁,h₂⟩ := Toric.Joint.infinity_bound (offline_iff.mp hv).1 hd
      ((normalized_divergence hd).mp hl)
    rw [Free.lift_heights,hg] at h₁
    rw [Free.lift_heights,hg,lift_card,hc] at h₂
    exact ⟨h₁,h₂⟩
  intro hh
  obtain ⟨V,hc,hg,hv,hl⟩ := (quantized_heights_infinity hd m h).mpr hh
  exact ⟨V,hc,hg,⟨fun z hz => (hv.1 z hz).ne',hv.2⟩,hl⟩

end RealModel.Cartesian



end ComplexGap


end Directions.Critical
