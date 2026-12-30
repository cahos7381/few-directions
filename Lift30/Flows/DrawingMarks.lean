/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingLimit

/-!
# Compatibility of the horizontal marks, clocks and physical realizations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}

variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

namespace Reads

theorem strict (h : Reads x S w) {i j : ℤ} (hij : i < j) :
    ∀ᶠ n in atTop, (S n).auxTime (w n) i < (S n).auxTime (w n) j := by
  filter_upwards [h.flags (i,0), h.flags (j,0)] with n hi hj
  exact (S n).increasing _ hij hi hj

theorem observes (h : Reads x S w) :
    Observes (clockData x) (fun n => (S n).auxTime (w n)) := by
  refine ⟨fun hij => h.strict hij, ?_⟩
  intro e k
  apply ((continuous_clock e k).tendsto x |>.comp h.conv).congr'
  filter_upwards [h.strict (show e < e+1 by omega),h.strict (show k < k+1 by omega)]
    with n he hk
  exact (S n).read_gap (w n) e k he hk

theorem valid (h : Reads x S w) (j : ℤ) :
    ∀ᶠ n in atTop, Projection.valid (S n).points ((w n).1+j) :=
  (h.flags (j,0)).mono fun n hn => (S n).valid_time (w n) j hn

theorem many_labels (h : Reads x S w) :
    Tendsto (fun n => count (S n).points) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [h.valid 0,h.valid m] with n hn hm
  have := hn.1
  have := hm.2
  omega

theorem layered (h : Reads x S w) :
    Layered (clockData x) (fun n => (S n).atTime (w n)) := by
  let J := 2*⌊B⌋₊+1
  have hJ (n : ℕ) : slots (S n).points ≤ J := slots_le (S n).cap
  have ht : ∀ᶠ n in atTop, (S n).atTime (w n) 0 < (S n).atTime (w n) J := by
    filter_upwards [h.valid 0,h.valid J] with n ha hb
    exact Projection.strict ha hb (by have := hJ n; omega)
  refine ⟨?_,⟨J,?_⟩,_,fun n => spacing (S n).points,h.observes,
    Eventually.of_forall (fun n => (spacing_pos (S n).points).le),?_,0,J,ht,?_⟩
  · intro i j hij
    filter_upwards [h.valid i,h.valid j] with n hi hj
    exact Projection.increasing hi hj (by omega)
  · intro i j hij
    filter_upwards [h.valid i,h.valid j] with n hi hj
    exact Projection.apart hi hj (by rw [add_sub_add_left_eq_sub]; have := hJ n; omega)
  · intro i j
    filter_upwards with n
    simp only [Sheet.auxTime,Sheet.atTime,resolved,Int.cast_add]
    ring
  have hm : Tendsto (fun n => (count (S n).points:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => (count (S n).points:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp h.many_labels)
  refine squeeze_zero' ?_ ?_ (hm.const_div_atTop 1)
  · filter_upwards [ht] with n hn
    exact div_nonneg (spacing_pos (S n).points).le (sub_nonneg.mpr hn.le)
  filter_upwards [h.valid 0,h.valid J,ht] with n ha hb hn
  exact spacing_bound ha hb hn

theorem draws (h : Reads x S w) :
    (system B).Drawing x (horiz x) (clockData x) := by
  refine ⟨_,fun n i => ((S n).pointAt (w n) i).re,fun n i => ((S n).pointAt (w n) i).im,
    h.layered, ?_, ?_, ?_⟩
  · intro t i k hs hl
    filter_upwards [h.swap hs, h.ranks t i, h.ranks t k] with n hn hi hk
    exact (S n).order_at (w n) hn (by rwa [hi,hk])
  · intro t i k hs
    exact (h.swap hs).mono fun n hn => (S n).meet_at (w n) hn
  · intro i
    exact (((continuous_horiz i).tendsto x).comp h.conv).congr'
      ((h.flags (0,i)).mono fun n hn => (S n).horiz_read _ i hn)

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

theorem marked {μ : Measure (State B)} (h : ∀ᵐ x ∂μ, x ∈ closure (samples B) ∧ Deep x) :
    (system B).Marked μ horiz clockData ∧ (∀ᵐ x ∂μ, (system B).Single x) ∧
      (∀ᵐ x ∂μ, (system B).FinitePlots x ⌊B⌋₊) := by
  have hr : ∀ᵐ x ∂μ, ∃ S w, Reads x S w := h.mono fun _ hx => reading hx.1 hx.2
  refine ⟨⟨fun i => (continuous_horiz i).measurable,
    fun e l => (continuous_clock e l).measurable, ?_, ?_⟩, ?_, ?_⟩
  · intro t k
    filter_upwards [hr] with x hx
    obtain ⟨_,_,he⟩ := hx
    exact ⟨he.transport t k,he.rotated t k⟩
  · exact hr.mono fun _ ⟨_,_,he⟩ => he.draws
  · exact hr.mono fun _ ⟨_,_,he⟩ => he.single
  · exact hr.mono fun _ ⟨_,_,he⟩ => he.plots

end Drawing

end Directions.BandGap.Lift.Rank

