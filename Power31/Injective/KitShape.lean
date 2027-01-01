/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandPools

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

abbrev aim (D : Kit x L) (Z S : ℝ) := TargetLevel (along x L) (display (high x L) Z S) D.c D.g
abbrev valid (D : Kit x L) (S : ℝ) := FrameWindow (along x L) (high x L) D.g S

def Locked (D : Kit x L) (W : Set (labels x L)) (S : ℝ) (p q : people x L) :=
  ∃ a ∈ W, joins x L p q a ∧ |whenAt x L a| ≤ shrinkFactor D.g * |S|

def Tips (D : Kit x L) (W : Set (labels x L)) (S : ℝ)
    (f : Fin 6 → people x L) (p : people x L) :=
  ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ l, l=i ∨ l=j ∨ l=k → D.valid S p (f l) ∧ D.Locked W S p (f l)

structure Rack (D : Kit x L) (W : Set (labels x L)) (Z S : ℝ)
    (Y : Set (people x L)) (f : Fin 6 → people x L) : Prop where
  nonzero : S ≠ 0
  box : ∀ i, InBox D.c D.g (D.w i) (along x L (f i)) (display (high x L) Z S (f i))
  pairs : ∀ i j, i ≠ j → D.Locked W S (f i) (f j)
  sees : ∀ p ∈ Y, D.Tips W S f p

def miss (D : Kit x L) (W : Set (labels x L)) (S : ℝ) (E : Finset (people x L)) (p : people x L) :=
  E.filter fun q => p ≠ q ∧ D.valid S p q ∧ ¬D.Locked W S p q

def avoid (D : Kit x L) (n : ℕ) (p : people x L) :=
  if D.Good n p then neighbors (D.points n) (D.lights n) p else ∅

theorem Locked.symm (h : D.Locked W S p q) : D.Locked W S q p := by
  obtain ⟨a,ha,he,hb⟩ := h
  exact ⟨a,ha,reverse he,hb⟩

theorem Locked.mono (h : D.Locked W S p q) {W' : Set (labels x L)} (hw : W ⊆ W') :
    D.Locked W' S p q := by
  obtain ⟨a,ha,he,hb⟩ := h
  exact ⟨a,hw ha,he,hb⟩

theorem avoid_small (D : Kit x L) (n : ℕ) (p : people x L) :
    (D.avoid n p).card ≤ 2*D.width n := by
  unfold avoid
  split
  · rename_i hp
    exact hp.sparse.le
  simp

theorem hit (h : D.Stage n) (ht : D.FrameTime n Z S) (hv : D.valid S p q)
    (ha : joins x L p q a) :
    |whenAt x L a| ≤ shrinkFactor D.g * |S| ∧ |whenAt x L a| ≤ D.radius*n := by
  rw [←D.drawn.sec ha]
  exact ⟨hv.bound D.centers.scale.pos (ht.nonzero h),
    (hv.smaller D.centers.scale.pos (ht.nonzero h)).le.trans ht.bound⟩

theorem avoid_locks (h : D.Stage n) (ht : D.FrameTime n Z S)
    (hp : D.Good n p) (hq : D.Good n q) (hne : p ≠ q) (hv : D.valid S p q)
    (he : q ∉ D.avoid n p) : D.Locked D.W S p q := by
  obtain ⟨a,ha⟩ := D.drawn.edges hne
  obtain ⟨hs,hb⟩ := hit h ht hv ha
  refine ⟨a,?_,ha,hs⟩
  by_contra hn
  apply he
  rw [avoid,ite_eq_left hp]
  exact mem_filter.mpr ⟨hq.1,a,(tags_iff h.ranges).mpr ⟨hb,hn⟩,ha⟩

theorem miss_small (h : D.Stage n) (ht : D.FrameTime n Z S)
    (hc : Pools D n Z S C) (hp : D.Good n p) (i : Fin 6) :
    (D.miss D.W S (C i) p).card ≤ 2*D.width n := by
  apply le_trans _ (D.avoid_small n p)
  apply card_le_card
  intro q hq
  obtain ⟨hq,hne,hv,hn⟩ := mem_filter.mp hq
  exact by_contra (fun hh => hn (avoid_locks h ht hp (hc.good i q hq) hne hv hh))

theorem Pools.between (hc : Pools D n Z S C) (hne : i₀ ≠ i₁)
    (hp : p ∈ C i₀) (hq : q ∈ C i₁) : p ≠ q ∧ D.valid S p q := by
  have hgap := D.centers.gap hne (hc.box _ _ hp) (hc.box _ _ hq)
  refine ⟨?_,hgap,?_⟩
  · intro he
    rw [he,sub_self,abs_zero] at hgap
    exact D.centers.scale.pos.not_ge hgap
  rw [←display_sec _ _ Z]
  exact D.centers.scale.mutual_time (D.centers.near (bounded _) (hc.box _ _ hp))
    (D.centers.near (bounded _) (hc.box _ _ hq)) hgap

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
