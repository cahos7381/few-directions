/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBracket

/-!
# Two observers meeting the same particle in different physical columns
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l j a b : ℤ}


theorem Reads.away (h : Reads x S w) (hs : (system B).Swap x j i k) (hj : j ≠ a) :
    ∀ᶠ n in atTop, cut S w n i k ≠ col S w n a := by
  filter_upwards [h.cut_eq hs,h.col_diff j a] with n he hn
  omega

theorem Reads.near (h : Reads x S w) (hs : (system B).Swap x j i k) (a : ℤ) :
    ∀ᶠ n in atTop, Angles.Close n (col S w n a) (cut S w n i k) := by
  filter_upwards [h.cut_eq hs,h.col_close j a] with n he hn
  rw [he]
  exact hn.1

theorem RealRead.observer (h : RealRead x S w z u g)
    (he : (system B).speed x i = (system B).speed x k)
    (hi : (system B).speed x i ≠ (system B).speed x j)
    (hl : (system B).speed x l ≠ (system B).speed x j)
    (hb : (system B).contact x j l ≠ a) :
    ∀ᶠ n in atTop, Angles.Observer (S n).points n (col S w n a)
      (bead S w n i) (bead S w n k) (bead S w n l) (bead S w n j) := by
  have hd := h.model.regular.typical.moves
  have h₁ := hd.contacts hi
  have h₂ := (system B).swap_symm (hd.contacts hl.symm)
  have hr := h.data
  filter_upwards [hr.mem j,hr.ne (ne_of_apply_ne _ hi),hr.ne (ne_of_apply_ne _ hl),
    hr.away h₂ hb,hr.near h₁ a,hr.near h₂ a,h.bracket he hi a] with n hm hi hl ht h₁ h₂ hf
  exact ⟨hm,hi,hl,ht,h₁,h₂,hf⟩

theorem Regular.observer {T : Set ℤ} (h : Regular x) (h₃ : (system B).Three x)
    (i l : ℤ) (hT : T.Finite) :
    ∃ j, (system B).speed x i ≠ (system B).speed x j ∧
      (system B).speed x l ≠ (system B).speed x j ∧ (system B).contact x j l ∉ T := by
  obtain ⟨r,hr,hr'⟩ := h₃.diverse i l
  have hf := hT.biUnion (fun a _ => h.localHits l a)
  obtain ⟨ε,he,ha⟩ := exists_between (lt_min (abs_pos.mpr (sub_ne_zero.mpr hr))
    (abs_pos.mpr (sub_ne_zero.mpr hr')))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ha
  obtain ⟨_,hN,_⟩ := h.typical.speeds r ε he
  obtain ⟨j,_,⟨hv,_⟩,hj⟩ := fills_far (fills_omit hN hf) 0
  have h₁ : (system B).speed x i ≠ (system B).speed x j := by
    intro he
    rw [he,abs_sub_comm] at ha
    exact ha.not_ge hv
  have h₂ : (system B).speed x l ≠ (system B).speed x j := by
    intro he
    rw [he,abs_sub_comm] at hb
    exact hb.not_ge hv
  refine ⟨j,h₁,h₂,fun hh => hj ?_⟩
  apply Set.mem_biUnion hh
  exact ⟨h₂.symm,rfl⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
