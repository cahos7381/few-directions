/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJBase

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

theorem algebraic_zero (ht : Admissible T) (hd : 1≤d)
    (ha : ∀ x∈T, ∀ y∈T, IsAlgebraic ℚ (x.2/y.2)) : Free.limitAt T d 0 := by
  obtain ⟨s,q,p,h,h'⟩ := GrowthTypes.classification ht
  have hs : s=0 := by
    by_contra! hn
    let i : Fin s := ⟨0,Nat.pos_of_ne_zero hn⟩
    obtain ⟨z,hz,hi⟩ := h.realized i
    apply h.independent.transcendental i
    rw [←hi]
    exact ha _ h.anchor _ hz
  subst s
  rcases h' with ⟨_,hl⟩|⟨_,hl⟩
  · exact Free.strict_decay hl hd
  by_cases he : d=1
  · subst d
    exact Free.uncorrected hl
  exact Free.strict_decay hl (by omega)

theorem zero (hd : 1≤d) (hm : 3≤m) (hh : 2≤h) (hhm : h≤m) :
    ∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Free.limitAt T d 0 := by
  let u := h-1
  let s := m-1
  have hu : 1≤u := by unfold u; omega
  have hs : 2≤s := by unfold s; omega
  have hus : u≤s := Nat.sub_le_sub_right hhm _
  have ht := Free.bent_admissible hu hs
  obtain ⟨hr,hp⟩ := Free.bent_real u s
  refine ⟨_,(Free.bent_card u s).trans (Nat.sub_add_cancel (by omega)),
    (Free.bent_heights hus).trans (Nat.sub_add_cancel (by omega)),hr,hp,ht,algebraic_zero ht hd ?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  simpa only [Free.bend,Rat.cast_div,Rat.cast_natCast] using isAlgebraic_ratCast ℚ (A:=ℂ)
    (((min i u)^2 + 1:ℕ)/(((min j u)^2 + 1:ℕ):ℚ))

theorem threshold (hd : 1≤d) (hm : 3≤m) (hh : h=d+1) (hhm : h≤m) (hr : D<m-1) :
    ∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Free.limitAt T d D := by
  obtain ⟨T,hc,hg,hR,hp,ha,hl⟩ := Free.coefficients hd (by omega) (by omega) hr
  exact ⟨T,hc.trans (by omega),hg.trans hh.symm,hR,hp,ha,hl⟩

theorem infinity (hd : 1≤d) (hh : d+2≤h) (hhm : h≤m) :
    ∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧ RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Diverges T d := by
  have hs : 1≤h-1 := by omega
  obtain ⟨T,hc,hg,hR,hp,ha,hl⟩ := threshold hs (by omega) (by omega : h=h-1+1) hhm
    (by omega : 1<m-1)
  have ho := (positive_order ha.external hs (by decide : 0<1) hl).2
  exact ⟨T,hc,hg,hR,hp,ha,larger ho (by omega)⟩

end Toric.Joint

end ComplexGap


end Directions.Critical
