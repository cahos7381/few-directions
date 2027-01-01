/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelGain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

variable {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {α β t p : ℝ}
def crosses (s : Finset ι) (f g : ι → ℝ) (t : ℝ) :=
  s.filter fun i => f i<t ∧ t≤g i
def volume (s : Finset ι) (f g : ι → ℝ) (t : ℝ) :=
  ∑ i∈s, max (min (g i) t - f i) 0

theorem volume_le (hf : ∀ i∈s, f i≤g i) (t : ℝ) :
    volume s f g t ≤ ∑ i∈s, (g i-f i) :=
  sum_le_sum fun i hi => max_le (sub_le_sub (min_le_left _ _) le_rfl) (sub_nonneg.mpr (hf i hi))

theorem volume_diff (hp : p<t) (h : ∀ i∈s, f i<t → f i≤p) :
    ((crosses s f g t).card:ℝ)*(t-p) ≤ volume s f g t - volume s f g p := by
  rw [volume,volume,←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show crosses s f g t ⊆ s from filter_subset _ _) (fun i _ _ =>
      sub_nonneg.mpr (max_le_max (sub_le_sub (min_le_min le_rfl hp.le) le_rfl) le_rfl)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  rw [min_eq_right hu,min_eq_right (hp.le.trans hu),
    max_eq_left (sub_nonneg.mpr hl.le),max_eq_left (sub_nonneg.mpr (h i hi hl))]
  exact le_of_eq (by ring)

theorem threshold (hf : ∀ i∈s, f i≤g i) (hab : α<β) :
    ∃ t, α<t ∧ t≤β ∧ ((crosses s f g t).card:ℝ) ≤ (∑ i∈s, (g i-f i))/(β-α) := by
  let D := (∑ i∈s, (g i-f i))/(β-α)
  let F := fun t => volume s f g t-D*t
  let T := insert β ((s.image f).filter fun z => α<z ∧ z≤β)
  have hh : F β≤F α := by
    have h₁ := volume_le hf β
    have h₂ : 0≤volume s f g α := sum_nonneg fun _ _ => le_max_right _ _
    have hd : D*(β-α)=(∑ i∈s, (g i-f i)) := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    unfold F
    linarith only [h₁,h₂,hd]
  obtain ⟨t,ht,hmin⟩ := exists_min_image T F ⟨β,mem_insert_self ..⟩
  have hub (z : ℝ) (hz : z∈T) : α<z ∧ z≤β := by
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨hab,le_rfl⟩
    exact (mem_filter.mp hz).2
  obtain ⟨hl,hu⟩ := hub _ ht
  let P := insert α (T.filter (·<t))
  obtain ⟨p,hp,hmax⟩ := exists_max_image P id ⟨α,mem_insert_self ..⟩
  have h₁ : p<t ∧ F t≤F p := by
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨hl,(hmin β (mem_insert_self ..)).trans hh⟩
    exact ⟨(mem_filter.mp h).2,hmin _ (mem_filter.mp h).1⟩
  have h₂ (i : ι) (hi : i∈s) (h : f i<t) : f i≤p := by
    rcases le_or_gt (f i) α with hv|hv
    · exact hv.trans (hmax _ (mem_insert_self ..))
    exact hmax _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_insert_of_mem
      (mem_filter.mpr ⟨mem_image_of_mem f hi,hv,h.le.trans hu⟩),h⟩))
  refine ⟨t,hl,hu,le_of_mul_le_mul_right ((volume_diff (g:=g) h₁.1 h₂).trans ?_)
    (sub_pos.mpr h₁.1)⟩
  change volume s f g t - volume s f g p ≤ D*(t-p)
  have := h₁.2
  unfold F at this
  linarith only [this]


end Label

end ComplexGap

end Directions.Critical
