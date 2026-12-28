module

public import Directions.Occupancy.OccupancyFacet

/-!
# Counting missing directions between the two exposed faces
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

/-- The representative of a direction matters only when the code occurs. -/
def axis (d : ℂ) :=
  if h : ∃ u, u ≠ (0:ℂ) ∧ code u = d then Classical.choose h else 0

theorem axis_spec (hd : d ∈ codes P) : axis d ≠ 0 ∧ code (axis d) = d := by
  have hh : ∃ u, u ≠ (0:ℂ) ∧ code u = d := by
    obtain ⟨x,-,y,-,hne,rfl⟩ := mem_codes.mp hd
    exact ⟨x-y,sub_ne_zero.mpr hne,rfl⟩
  rw [axis,dite_eq_left hh]
  exact Classical.choose_spec hh

/-- Those marked points strictly between the two supporting lines parallel to d. -/
def shadow (V : Finset ℂ) (d : ℂ) :=
  V \ (topFace V (axis d) ∪ topFace V (-axis d))

/-- Missing directions only count when the corresponding line has marks on both sides. -/
def unseen (P : Finset ℂ) (d a : ℂ) := ∀ x∈P, x ≠ a → code (x-a) ≠ d

def missing (P V : Finset ℂ) (d : ℂ) := (shadow V d).filter (unseen P d)

def debt (P V : Finset ℂ) : ℕ := ∑ d∈codes P, (missing P V d).card

theorem shadow_mono (hs : V ⊆ S) (d : ℂ) : shadow V d ⊆ shadow S d := by
  intro a ha
  obtain ⟨ha,h⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hs ha,fun h' => h (mem_union.mpr ?_)⟩
  rcases mem_union.mp h' with h₁|h₂
  · exact Or.inl (mem_top.mpr ⟨ha,fun b hb => (mem_top.mp h₁).2 b (hs hb)⟩)
  exact Or.inr (mem_top.mpr ⟨ha,fun b hb => (mem_top.mp h₂).2 b (hs hb)⟩)

theorem debt_mono (hs : V ⊆ S) (P : Finset ℂ) : debt P V ≤ debt P S := by
  refine sum_le_sum fun d _ => card_le_card (filter_subset_filter _ (shadow_mono hs d))

theorem shadow_cut (hd : d ∈ codes P) (ha : a ∈ shadow V d)
    (hx : x ≠ a) (he : code (x-a)=d) : cuts V x a := by
  obtain ⟨hu,hu'⟩ := axis_spec hd
  obtain ⟨ha',h⟩ := mem_sdiff.mp ha
  have h₁ : ∃ b∈V, det (axis d) a < det (axis d) b := by
    by_contra! hh
    exact h (mem_union.mpr (Or.inl (mem_top.mpr ⟨ha',hh⟩)))
  have h₂ : ∃ c∈V, det (axis d) c < det (axis d) a := by
    by_contra! hh
    refine h (mem_union.mpr (Or.inr (mem_top.mpr ⟨ha',fun b hb => ?_⟩)))
    have := hh b hb
    simp only [det,neg_re,neg_im] at this ⊢
    linarith
  obtain ⟨b,hb,hb'⟩ := h₁
  obtain ⟨c,hc,hc'⟩ := h₂
  have hd' := he.trans hu'.symm
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hx) hu).mp hd'
  have hn : r ≠ 0 := by
    intro he'
    rw [he',zero_smul] at hr
    exact (sub_ne_zero.mpr hx) hr.symm
  have hr' (z : ℂ) : turn x a z = -r * (det (axis d) z - det (axis d) a) := by
    rw [turn_formula,← neg_sub x a,← hr,show -(r • axis d)=(-r) • axis d by simp]
    simp only [det,smul_re,smul_im,smul_eq_mul]
    have := level_eq hu hx hd'
    unfold det at this
    linear_combination r * this
  rcases hn.lt_or_gt with hr0|hr0
  · exact ⟨⟨c,hc,by rw [hr'];exact mul_neg_of_pos_of_neg (neg_pos.mpr hr0) (sub_neg.mpr hc')⟩,
      b,hb,by rw [hr'];exact mul_pos (neg_pos.mpr hr0) (sub_pos.mpr hb')⟩
  exact ⟨⟨b,hb,by rw [hr'];exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr0) (sub_pos.mpr hb')⟩,
    c,hc,by rw [hr'];exact mul_pos_of_neg_of_neg (neg_neg_of_pos hr0) (sub_neg.mpr hc')⟩

end Occupancy
end Directions
