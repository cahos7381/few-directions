module

public import Directions.Reduction.OccupancyHeavyLine

/-!
# Excess weight seen by an off-line point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

theorem fan_free (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (ht : turn a b c ≠ 0)
    (hh : ∀ x∈layer V w (w c), turn a b x = 0) :
    code (a-b) ∉ (layer V w (w c)).image (fan c) ∧
      Set.InjOn (fan c) ↑(layer V w (w c)) := by
  obtain ⟨hu,he⟩ := axis_spec (code_sub_mem ha hb hab)
  have h₁ (x : ℂ) (hx : x∈layer V w (w c)) :=
    (pair_level ha hb hab x).mpr (hh x hx)
  have h₂ : det (axis (code (a-b))) c ≠ det (axis (code (a-b))) a :=
    fun h => ht ((pair_level ha hb hab c).mp h)
  have hn (x : ℂ) (hx : x∈layer V w (w c)) : x ≠ c := by
    intro h
    subst x
    exact ht (hh c hx)
  have h₃ (x : ℂ) (hx : x∈layer V w (w c)) : fan c x ≠ code (a-b) := by
    intro h
    exact h₂ ((level_eq hu (hn _ hx) (h.trans he.symm)).symm.trans (h₁ _ hx))
  constructor
  · rintro h
    obtain ⟨x,hx,hf⟩ := mem_image.mp h
    exact h₃ _ hx hf
  intro x hx y hy heq
  by_contra hne
  have hd := (collide hu hne ((h₁ x hx).trans (h₁ y hy).symm)).trans he
  apply h₃ x hx
  rw [fan,← hd,code_eq_iff_det (sub_ne_zero.mpr (hn _ hx)) (sub_ne_zero.mpr hne)]
  have hz := (code_eq_iff_det (sub_ne_zero.mpr (hn _ hx))
    (sub_ne_zero.mpr (hn _ hy))).mp heq
  simp only [det,sub_re,sub_im] at hz ⊢
  linarith

theorem heavy_fan (hm : capacity V w M) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (ht : turn a b c ≠ 0) (hh : ∀ x∈layer V w (w c), turn a b x = 0) :
    (∑ x∈V, (w x-w c)) ≤
      ∑ d∈(layer V w (w c)).image (fan c), (M d-2*w c) := by
  rw [sum_image (fan_free ha hb hab ht hh).2]
  have h : (∑ x∈V, (w x-w c)) = ∑ x∈layer V w (w c), (w x-w c) := by
    refine (sum_subset (f:=fun x => w x-w c)
      (show layer V w (w c) ⊆ V from filter_subset ..) ?_).symm
    exact fun x hx hh => Nat.sub_eq_zero_of_le (le_of_not_gt
      (fun h' => hh (mem_filter.mpr ⟨hx,h'⟩)))
  rw [h]
  refine sum_le_sum (fun x hx => ?_)
  have he := pair_capacity hm (mem_filter.mp hx).1 hc
    (ne_of_apply_ne w (mem_filter.mp hx).2.ne')
  unfold fan
  omega

theorem high (hm : capacity V w M) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (ht : turn a b c ≠ 0)
    (h₁ : w c ≤ w a) (h₂ : w c ≤ w b) (hh : ∀ x∈layer V w (w c), turn a b x = 0) :
    2*(∑ x∈V, (w x-w c)) ≤ ∑ d∈codes V, (M d-2*w c) := by
  have hs : (layer V w (w c)).image (fan c) ⊆ codes V := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact code_sub_mem (mem_filter.mp hx).1 hc (ne_of_apply_ne w (mem_filter.mp hx).2.ne')
  refine le_trans ?_ (sum_le_sum_of_subset (insert_subset (code_sub_mem ha hb hab) hs))
  rw [sum_insert (fan_free ha hb hab ht hh).1,two_mul]
  exact Nat.add_le_add (heavy_line hm ha hb hab h₁ h₂ hh) (heavy_fan hm ha hb hc hab ht hh)

end Occupancy
end Directions
