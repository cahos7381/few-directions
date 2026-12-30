/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.RealRow

/-!
# Stationary obstruction with finite readback in place of exact general position
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open MeasureTheory
open _root_.Lift30 (ClockRigidity TangentSupply ClockCover)

variable {g : Grid ℤ} {v u τ : ℤ → ℝ} {W : Set (Active g)} {w : Fin 6 → ℝ}
  {h gap η ρ M : ℝ}

def Supply (g : Grid ℤ) (v u τ : ℤ → ℝ) : Prop :=
  ∃ W w h gap η ρ M, TangentSupply v u (time g τ) (meets g) W w h gap η ρ M

theorem frames (hp : Preliminary g v u τ)
    (hs : TangentSupply v u (time g τ) (meets g) W w h gap η ρ M) :
    Exact.FrameSystem v u (time g τ) (meets g) W M :=
  ⟨hs.finite,active g,hs.shorten_frame hp.flip,hs.cover_frame hp.flip⟩

theorem Readback.layered (h : Readback g v u τ) (hp : Preliminary g v u τ)
    (hs : Supply g v u τ) (hr : ClockRigidity v (time g τ) (meets g)) :
    BoundedTime g τ := by
  obtain ⟨V,U,T,hd,B,ht⟩ := h
  obtain ⟨W,w,c,gap,η,ρ,M,hs⟩ := hs
  obtain ⟨r,s,z,h₃⟩ := hp.triple
  refine ⟨B,fun i j hij => ?_⟩
  exact hd.distinct (frames hp hs) (show (0:ℤ) ≠ 1 by decide) hr h₃ (ht i j (by have hh := neg_le_abs (i.val-j.val); omega))

theorem Supply.cover (h : Supply g v u τ) : ∃ D M, ClockCover v u D M := by
  obtain ⟨W,w,c,gap,η,ρ,M,h⟩ := h
  exact ⟨_,_,h.boxes.clockCover⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Ω → Grid ℤ} {V U T : Ω → ℤ → ℝ}

theorem Process.obstruction_readback [IsFiniteMeasure μ] (h : Process μ G V U) :
    ∀ᵐ ω ∂μ, ∀ τ : ℤ → ℝ,
      Preliminary (G ω) (V ω) (U ω) τ →
      Readback (G ω) (V ω) (U ω) τ →
      Supply (G ω) (V ω) (U ω) τ →
      ClockRigidity (V ω) (time (G ω) τ) (meets (G ω)) →
      LocalLimits (G ω) (V ω) (U ω) τ → False := by
  filter_upwards [h.obstruction] with ω he τ hp hb hs hr hl
  obtain ⟨D,M,hc⟩ := hs.cover
  exact he τ D M (hp.upgrade (hb.layered hp hs hr)) hc hr hl

theorem no_readback [IsProbabilityMeasure μ] (h : Process μ G V U)
    (hp : ∀ᵐ ω ∂μ, Preliminary (G ω) (V ω) (U ω) (T ω))
    (hb : ∀ᵐ ω ∂μ, Readback (G ω) (V ω) (U ω) (T ω))
    (hs : ∀ᵐ ω ∂μ, Supply (G ω) (V ω) (U ω) (T ω))
    (hr : ∀ᵐ ω ∂μ, ClockRigidity (V ω) (time (G ω) (T ω)) (meets (G ω)))
    (hl : ∀ᵐ ω ∂μ, LocalLimits (G ω) (V ω) (U ω) (T ω)) : False := by
  obtain ⟨ω,he,hp,hb,hs,hr,hl⟩ :=
    (h.obstruction_readback.and (hp.and (hb.and (hs.and (hr.and hl))))).exists
  exact he _ hp hb hs hr hl

end Directions.BandGap.Lift.Tail
