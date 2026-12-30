/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildLimit

/-!
# Stationary transport of particle coordinates and clock data
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wild.Paths
namespace Drawing

open Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
variable {B : ℝ}

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

namespace Reads

theorem strict (h : Reads x S w) {i j : ℤ} (hij : i < j) :
    ∀ᶠ n in atTop, (S n).atTime (w n) i < (S n).atTime (w n) j := by
  filter_upwards [h.flags (i,0), h.flags (j,0)] with n hi hj
  exact (S n).increasing _ hij hi hj

theorem observes (h : Reads x S w) :
    Observes (clockData x) (fun n => (S n).atTime (w n)) := by
  refine ⟨fun hij => h.strict hij, ?_⟩
  intro e k
  apply ((continuous_clock e k).tendsto x |>.comp h.conv).congr'
  filter_upwards [h.strict (show e < e+1 by omega),h.strict (show k < k+1 by omega)]
    with n he hk
  exact (S n).read_gap (w n) e k he hk

theorem valid (h : Reads x S w) (j : ℤ) :
    ∀ᶠ n in atTop, Projection.Raw.valid (S n).points ((w n).1+j) :=
  (h.flags (j,0)).mono fun n hn => (S n).valid_time (w n) j hn

theorem many_labels (h : Reads x S w) :
    Tendsto (fun n => count (S n).points) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [h.valid 0,h.valid m] with n hn hm
  have := hn.1
  have := hm.2
  omega

theorem transport (h : Reads x S w) (t k i : ℤ) :
    horiz ((system B).root x t k) ((system B).rank x t i - k) = horiz x i := by
  rw [root_eq]
  have ht := ((continuous_shift (t,k)).tendsto x).comp h.conv
  apply tendsto_nhds_unique (((continuous_horiz _).tendsto _).comp ht)
  apply (((continuous_horiz i).tendsto x).comp h.conv).congr'
  filter_upwards [h.ranks t i] with n hn
  rw [← hn]
  exact ((S n).horiz_move (w n) t k i).symm.trans (by rw [root_eq]; rfl)

theorem rotated (h : Reads x S w) (t k : ℤ) :
    Rotated (clockData x) (clockData ((system B).root x t k)) t := by
  rw [root_eq]
  intro e l
  have ht := ((continuous_shift (t,k)).tendsto x).comp h.conv
  apply tendsto_nhds_unique (((continuous_clock _ _).tendsto _).comp ht)
  apply (((continuous_clock (t+e) (t+l)).tendsto x).comp h.conv).congr'
  filter_upwards with n
  have he := (S n).rotate (w n) t k e l
  rw [root_eq] at he
  exact he.symm

end Reads

end Drawing

end Directions.BandGap.Lift.Rank.Wild
