/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankProfile

/-!
# Every coordinate of a normalized profile has a canonical value
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Profile

variable {p : Profile} {v : ℤ → ℝ} {a : ℝ} {t X Y : Clock}

theorem sigma_eq (hd : p.d.Drifts v) : p.σ = v := by
  funext i
  apply Tendsto.limsup_eq
  simpa only [Function.comp_def,Int.cast_natCast] using
    (show Tendsto (fun j => (p.d.rank j i:ℝ)/(j:ℝ)) cofinite (𝓝 (v i)) from hd i).comp
      (tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite)

theorem Ready.drifts (h : p.Ready) : p.d.Drifts p.σ := by
  obtain ⟨v,hv,_⟩ := h.drift
  rw [sigma_eq (p:=p) hv]
  exact hv

theorem Ready.injective (h : p.Ready) : Injective p.σ := by
  obtain ⟨v,hv,hi⟩ := h.drift
  rw [sigma_eq (p:=p) hv]
  exact hi

theorem Ready.triangles (h : p.Ready) : p.d.Triangles p.scale := by
  obtain ⟨t,X,Y,ho,_,he,hx⟩ := h.drawn
  exact ho.triangles p.exists_clock.choose_spec he hx h.marked

theorem Ready.calibrate (h : p.Ready) (hp : p.HasPeak)
    (hi : Interleaved p.σ) : p.Timed := by
  obtain ⟨t,X,Y,ho,hm,he,hx⟩ := h.drawn
  have hc : Calibrates t (pivot p.θ) (dial p.θ) := ho.calibrate (pivot_peak hp)
  have hx' := hm.opposite h.drifts hx h.marked
  have hu := he.intercepts hx hc
  have hs := p.exists_clock.choose_spec
  have hc' := hs.calibrate (pivot_peak hp)
  have ht := hc'.mono hs.reads
  exact ⟨hp,h.drifts,h.injective,hx',h.initial,ht,hc.zero,
    hu.mono h.drifts h.injective hx' h.initial ht hc.zero,hu,
    hu.nonflat h.drifts h.marked (Diagram.proper_of_movement h.motion) hi ht (hc'.unit hs.reads)⟩

theorem Timed.chart (h : p.Timed) (ho : Layered p.θ t)
    (he : Realizes p.d t X Y) (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (p.x i))) :
    ChartLimit (Frame.calibrate t X Y (pivot p.θ)) t X Y (dial p.θ) p.x p.second :=
  ho.chart (pivot_peak h.1) he hx

theorem Timed.normalize (h : p.Timed)
    (hc : ∃ a b, Calibrated p.x p.second (dial p.θ) p.σ a b) : p.Normal := by
  obtain ⟨a,b,hb⟩ := hc
  refine ⟨h,a,?_⟩
  rw [clockSpeed_of_slope hb.rate]
  exact hb

theorem normalized_second (h : p.Timed)
    (hc : Calibrated p.x p.second (dial p.θ) p.σ a (clockSpeed p.θ)) :
    p.U = (fun i => p.second i/a) := by
  funext i
  have he := hc.crossing h.2.crossing i 0
  have hz : p.second 0 = 0 := by simp [second,reference]
  simp only [hz,zero_div,sub_zero] at he
  exact he.symm

theorem Normal.crossing (h : p.Normal) : Intercepts p.d p.V p.U p.T := by
  obtain ⟨ht,a,hc⟩ := h
  rw [normalized_second ht hc]
  exact hc.crossing ht.2.crossing

theorem Normal.rows (h : p.Normal) (hr : p.Ready) (hl : Law p.V) :
    Tail.Preliminary p.grid p.V p.U p.T ∧ Tail.Readback p.grid p.V p.U p.T := by
  obtain ⟨ht,a,hc⟩ := h
  obtain ⟨t,X,Y,ho,_,he,hx⟩ := hr.drawn
  rw [normalized_second ht hc]
  exact hc.row ht.2 p.matchings hr.motion hl (ht.chart ho he hx) he ho

end Directions.BandGap.Lift.Rank.Profile
