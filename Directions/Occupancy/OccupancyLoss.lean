module

public import Directions.Occupancy.OccupancyShadow

/-!
# The shortfall per direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem shadow_loss (hd : d ∈ codes P) (ha : a ∈ shadow V d) :
    loss P V d a = if unseen P d a then 2 else 0 := by
  by_cases h : unseen P d a
  · have he : cost P V d a = 0 := by
      refine sum_eq_zero fun x hx => ?_
      by_cases he : x=a
      · simp [he,weight]
      rw [ite_eq_right (h x hx he)]
    rw [loss,he,ite_eq_left h]
  rw [ite_eq_right h,loss]
  unfold unseen at h
  push Not at h
  obtain ⟨x,hx,hxa,he⟩ := h
  have hh : a ∉ supports V x :=
    fun hm => (mem_supports.mp hm).2.2 (shadow_cut hd ha hxa he)
  have hl := le_cost hx he V
  rw [weight,ite_eq_right hxa,ite_eq_right hh] at hl
  exact Nat.sub_eq_zero_of_le hl

theorem shadow_total (V : Finset ℂ) (hd : d ∈ codes P) :
    ∑ a ∈ shadow V d, loss P V d a = 2*(missing P V d).card := by
  rw [missing,mul_comm,← smul_eq_mul,← sum_const,sum_filter]
  exact sum_congr rfl (fun _ ha => shadow_loss hd ha)

theorem total_loss_eq (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card)
    (hd : d ∈ codes P) :
    ∑ a∈V, loss P V d a = 2*(missing P V d).card + 4 := by
  have hv := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨hu,hu'⟩ := axis_spec hd
  have h := face_loss_eq hg hs hv hu
  have h' := face_loss_eq hg hs hv (neg_ne_zero.mpr hu)
  rw [hu'] at h
  rw [code_neg,hu'] at h'
  have hf : topFace V (axis d) ∪ topFace V (-axis d) ⊆ V :=
    union_subset (filter_subset ..) (filter_subset ..)
  rw [← sum_sdiff hf,sum_union (separate hg hs hn hu),h,h',
    show V \ (topFace V (axis d) ∪ topFace V (-axis d)) = shadow V d from rfl,
    shadow_total V hd]

theorem price (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hd : d ∈ codes P) :
    (∑ a∈V, cost P V d a) + 2*(missing P V d).card = 2*(V.card-2) := by
  have h : (∑ a∈V, cost P V d a) + ∑ a∈V, loss P V d a = V.card*2 := by
    rw [← sum_add_distrib]
    exact sum_const_nat (fun _ ha => Nat.add_sub_of_le (cost_le hg (hs ha) V d))
  rw [total_loss_eq hg hs hn hd] at h
  omega

end Occupancy
end Directions
