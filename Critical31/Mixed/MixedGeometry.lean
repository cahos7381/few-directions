/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedInterior
public import Critical31.Extreme.ExtremeInitial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

def FourSingles (C : IndexedSpokes) : Prop :=
  ∃ i : ℤ, C.d i=1 ∧ C.d (i+1)=1 ∧ C.d (i+2)=1 ∧ C.d (i+3)=1 ∧
    Directions.turn (C.p i) (C.p (i+1)) (C.p (i+2)) = 0 ∧
    Directions.turn (C.p (i+1)) (C.p (i+2)) (C.p (i+3)) = 0

namespace Span

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool} (W : C.Span l m f)
include W

theorem no_four (hn : ¬C.FourSingles) (i : ℕ) (hi : i+4 < m.length) (hf : 0 < i ∨ f=true)
    (h₁ : n m i=1) (h₂ : n m (i+1)=1) (h₃ : n m (i+2)=1) (h₄ : n m (i+3)=1) :
    ¬(Directions.turn (C.chartPt l i 0) (C.chartPt l (i+1) 0) (C.chartPt l (i+2) 0) = 0 ∧
      Directions.turn (C.chartPt l (i+1) 0) (C.chartPt l (i+2) 0) (C.chartPt l (i+3) 0) = 0) := by
  intro h
  apply hn
  rw [W.eq _ (by omega) hf] at h₁
  rw [W.eq _ (by omega) (Or.inl (by omega))] at h₂ h₃ h₄
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,←add_assoc] at h₂ h₃ h₄
  refine ⟨l+i,h₁,h₂,h₃,h₄,?_⟩
  simpa only [chartPt,pt_zero,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,←add_assoc,
    frame_turn (C.adj_pos l).ne',div_eq_zero_iff,(C.adj_pos _).ne',or_false] using h

theorem facts (ht : C.T=1) (hn : ¬C.FourSingles) : MixedFacts m (C.chartPt l) f where
  two := W.two
  pos := W.pos
  first := (C.chartPt_zero _ _).trans (C.window_first _)
  second := (C.chartPt_zero _ _).trans (C.window_second _)
  horizontal := fun a _ => C.chartPt_im _ a
  radii := by
    intro a b h hb
    have hi := W.radius (i:=0) (by have := W.two;omega) hb
    rw [Nat.cast_zero,add_zero] at hi
    rw [chartPt_re,chartPt_re]
    exact value_lt h hi
  height := by
    intro i a hi hj ha
    rw [chartPt_height]
    exact mul_pos (C.val_pos (W.radius hj ha)) (W.base_height hi hj)
  radial := by
    intro i a b hi hj h hb
    rw [chartPt_height,chartPt_height]
    exact mul_lt_mul_of_pos_right (value_lt h (W.radius hj hb)) (W.base_height hi hj)
  along := by
    intro i a b _ _ _
    rw [chartPt,chartPt,frame_det (C.adj_pos _).ne',pt,pt,det_smul_left,det_smul_right,
      det_self,mul_zero,mul_zero,zero_div]
  order := fun _ _ _ _ hi hj ha hb => W.chart_order hi hj ha hb
  no_four := W.no_four hn
  sums := fun _ _ _ _ hi hj ha hb => W.sums ht hi hj ha hb
  diffs := fun _ _ _ _ hi hj ha hb => W.diffs ht hi hj ha hb
  diagonal := fun _ _ _ hi ha hb => W.offset hi ha hb
  three := fun _ hi => W.three ht hi
  long_init := W.long_initial ht

theorem window (ht : C.T=1) (hn : ¬C.FourSingles) : MixedWindow m (C.chartPt l) f :=
  ⟨W.facts ht hn,fun _ h => (W.shorten h).facts ht hn⟩

end Span

end IndexedSpokes

end Directions.Critical
