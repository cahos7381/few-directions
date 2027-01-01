/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.HeightJoint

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

theorem nonflat_sizes (ht : ¬Flat T) :
    3≤T.card ∧ 2≤(Free.heights T).card ∧ (Free.heights T).card≤T.card := by
  unfold Flat at ht
  push Not at ht
  obtain ⟨p,hp,z,hz,w,hw,h⟩ := ht
  refine ⟨two_lt_card.mpr ⟨_,hp,_,hz,_,hw,?_,?_,?_⟩,one_lt_card.mpr ?_,card_image_le⟩
  · rintro rfl
    simp [determinant] at h
  · rintro rfl
    simp [determinant] at h
  · rintro rfl
    apply h
    unfold determinant
    ring
  by_cases he : p.2=z.2
  · refine ⟨_,mem_image_of_mem Prod.snd hp,_,mem_image_of_mem Prod.snd hw,?_⟩
    intro he'
    exact h (by simp [determinant,←he,←he'])
  exact ⟨_,mem_image_of_mem Prod.snd hp,_,mem_image_of_mem Prod.snd hz,he⟩

/-- The test on phase orders only changes the last alternative. -/
def Permitted (test : ℕ → Prop) (d m h D : ℕ) : Prop :=
  3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧
    ∃ f N : ℕ, test f ∧ 0<f ∧ 0<N ∧ D=f.totient*N ∧ h≤f*(d+N)))

theorem permitted_iff (hd : 1≤d) (signed : Prop) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ (signed → RealTemplate T) ∧
      (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Free.limitAt T d D) ↔
      Permitted (fun f => signed → f≤2) d m h D := by
  constructor
  · rintro ⟨T,rfl,rfl,hr,he,ht,hl⟩
    obtain ⟨hm,hh,hhm⟩ := nonflat_sizes ht
    refine ⟨hm,hh,hhm,?_⟩
    by_cases hD : D=0
    · exact Or.inl hD
    rcases finite_profile he hd (Nat.pos_of_ne_zero hD) hl with
      hsmall|⟨hlarge,p,hp,q,f,N,B,hc,hN,hD',hu⟩
    · exact Or.inr (Or.inl hsmall)
    refine Or.inr (Or.inr ⟨hlarge,f,N,?_,hc.pos,hN,hD',hu⟩)
    intro hs
    have hf := ((Volume.signed_iff hc).mp (ratio_real (hr hs) hp)).2
    omega
  rintro ⟨hm,hh,hhm,rfl|⟨hs,hD⟩|⟨hg,f,N,hf',hf,hN,rfl,hu⟩⟩
  · obtain ⟨T,hc,ht,hr,_,ha,hl⟩ := zero hd hm hh hhm
    exact ⟨T,hc,ht,fun _ => hr,ha.external,Strip.not_flat ha,hl⟩
  · obtain ⟨T,hc,ht,hr,_,ha,hl⟩ := threshold hd hm hs hhm hD
    exact ⟨T,hc,ht,fun _ => hr,ha.external,Strip.not_flat ha,hl⟩
  obtain ⟨T,hc,ht,ha,hl,hR,_⟩ := phases hd hg hhm hf hN hu
  exact ⟨T,hc,ht,fun hs => hR (hf' hs),ha.external,Strip.not_flat ha,hl⟩

def ComplexAllowed (d m h D : ℕ) : Prop :=
  3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧
    ∃ f N : ℕ, 0<f ∧ 0<N ∧ D=f.totient*N ∧ h≤f*(d+N)))

theorem complex_spectrum (hd : 1≤d) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧
      (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Free.limitAt T d D) ↔ ComplexAllowed d m h D := by
  simpa only [Permitted,ComplexAllowed,false_implies,true_and] using
    permitted_iff (m:=m) (h:=h) (D:=D) hd False

theorem complex_infinity (hd : 1≤d) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧
      (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Diverges T d) ↔ d+2≤h ∧ h≤m := by
  constructor
  · rintro ⟨T,rfl,rfl,he,_,hl⟩
    exact infinity_bound he hd hl
  rintro ⟨hh,hhm⟩
  obtain ⟨T,hc,ht,_,_,ha,hl⟩ := infinity hd hh hhm
  exact ⟨T,hc,ht,ha.external,Strip.not_flat ha,hl⟩

end Toric.Joint

end ComplexGap


end Directions.Critical
