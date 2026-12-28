module

public import Directions.Occupancy.OccupancySeparation

/-!
# The extreme rays seen from an exterior observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

def slope (u x a : ℂ) : ℝ := det (I*u) (a-x) / det u (a-x)

theorem compare (ha : 0 < det u (a-x)) (hb : 0 < det u (b-x)) :
    slope u x a ≤ slope u x b ↔ 0 ≤ turn x a b := by
  have h : u ≠ 0 := by
    intro he
    simp [he,det] at ha
  have he : det (I*u) (b-x) * det u (a-x) - det (I*u) (a-x) * det u (b-x) =
      normSq u * turn x a b := by
    simp only [turn,det,I_mul_re,I_mul_im,normSq_apply,sub_re,sub_im]
    ring
  rw [slope,slope,div_le_div_iff₀ ha hb,← sub_nonneg,he]
  exact mul_nonneg_iff_of_pos_left (normSq_pos.mpr h)

theorem angular (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hx : x ∈ P)
    (hi : x ∉ interior (convexHull ℝ (V : Set ℂ))) :
    ∃ a ∈ V.erase x, ∃ b ∈ V.erase x, a ≠ b ∧
      ∀ c∈V, 0 ≤ turn x a c ∧ 0 ≤ turn x c b := by
  obtain ⟨u,hu⟩ := strict_det hg hs hn hx hi
  have he : 1 < (V.erase x).card := by
    by_cases hm : x∈V
    · rw [card_erase_of_mem hm]
      omega
    rw [erase_eq_of_notMem hm]
    omega
  have hv := card_pos.mp (show 0 < (V.erase x).card by omega)
  obtain ⟨a,ha,hmin⟩ := exists_min_image _ (slope u x) hv
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ (slope u x) hv
  have hall (c : ℂ) (hc : c ∈ V) : 0 ≤ turn x a c ∧ 0 ≤ turn x c b := by
    by_cases he : c=x
    · subst c
      simp [turn,det]
    have h := mem_erase.mpr ⟨he,hc⟩
    exact ⟨(compare (hu _ ha) (hu _ h)).mp (hmin c h),
      (compare (hu _ h) (hu _ hb)).mp (hmax c h)⟩
  refine ⟨a,ha,b,hb,?_,hall⟩
  intro hab
  subst b
  obtain ⟨c,hc,hac⟩ : ∃ c∈V.erase x, a ≠ c := by
    obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp he
    by_cases he : a=c
    · exact ⟨d,hd,he.symm ▸ hcd⟩
    exact ⟨c,hc,he⟩
  obtain ⟨hxa,ha'⟩ := mem_erase.mp ha
  obtain ⟨hxc,hc'⟩ := mem_erase.mp hc
  obtain ⟨hl,hr⟩ := hall c hc'
  rw [reverse] at hr
  exact hg.turn_ne hx (hs ha') (hs hc') hxa.symm hxc.symm hac (by linarith)

theorem support_card (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hx : x ∈ P)
    (hi : x ∉ interior (convexHull ℝ (V : Set ℂ))) :
    (supports V x).card = 2 := by
  obtain ⟨a,ha,b,hb,hab,hall⟩ := angular hg hs hn hx hi
  obtain ⟨hxa,ha'⟩ := mem_erase.mp ha
  obtain ⟨hxb,hb'⟩ := mem_erase.mp hb
  refine le_antisymm (supports_le hg hs hx) (one_lt_card.mpr ⟨a,?_,b,?_,hab⟩)
  · refine mem_supports.mpr ⟨ha',hxa.symm,?_⟩
    rintro ⟨⟨c,hc,h⟩,-⟩
    exact h.not_ge (hall c hc).1
  refine mem_supports.mpr ⟨hb',hxb.symm,?_⟩
  rintro ⟨-,c,hc,h⟩
  rw [reverse] at h
  exact h.not_ge (neg_nonpos.mpr (hall c hc).2)

theorem lower_eq (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hx : x ∈ P) :
    ∑ a ∈ V, weight V x a = 2*(V.card-2) + 2*bonus V x := by
  have h := weight_total V x
  unfold bonus
  by_cases hi : x ∈ interior (convexHull ℝ (V : Set ℂ))
  · rw [inner_supports hi,card_empty] at h
    rw [ite_eq_left hi]
    split_ifs at h ⊢ <;> omega
  rw [support_card hg hs hn hx hi] at h
  rw [ite_eq_right hi]
  split_ifs at h <;> omega

end Occupancy
end Directions
