module

public import Directions.Reduction.OccupancyHeavyFan

/-!
# A weighted eight-fifths bound from the ordinary direction inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

theorem off_line (hn : ¬Collinear ℝ (V : Set ℂ)) (ha : a ∈ V) (hab : a ≠ b) :
    (V.filter fun x => turn a b x ≠ 0).Nonempty := by
  by_contra hh
  apply hn
  rw [collinear_iff_of_mem (show a∈(V : Set ℂ) from ha)]
  refine ⟨b-a,fun x hx => ?_⟩
  by_cases he : x=a
  · exact ⟨0,by simp [he]⟩
  have hz : turn a b x = 0 := by
    by_contra h
    exact hh ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  have hd := (code_eq_iff_det (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr he)).mpr hz
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr he) (sub_ne_zero.mpr hab.symm)).mp hd.symm
  exact ⟨r,by rw [hr,vadd_eq_add,sub_add_cancel]⟩

theorem heavy_triangle (hn : ¬Collinear ℝ (V : Set ℂ)) (w : ℂ → ℕ) :
    ∃ a∈V, ∃ b∈V, ∃ c∈V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ turn a b c ≠ 0 ∧
      w c ≤ w a ∧ w c ≤ w b ∧ ∀ x∈layer V w (w c), turn a b x = 0 := by
  have hv : V.Nonempty := by
    by_contra h
    apply hn
    rw [not_nonempty_iff_eq_empty.mp h,coe_empty]
    exact (collinear_pair ℝ (0:ℂ) 1).subset (Set.empty_subset _)
  obtain ⟨a,ha,hmax⟩ := exists_max_image V w hv
  have he : (V.erase a).Nonempty := by
    by_contra h
    apply hn
    apply (collinear_pair ℝ a a).subset
    intro x hx
    by_cases hn : x=a
    · simp [hn]
    exact False.elim (h ⟨x,mem_erase.mpr ⟨hn,hx⟩⟩)
  obtain ⟨b,hb,hmax'⟩ := exists_max_image _ w he
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  obtain ⟨c,hc,hmax''⟩ := exists_max_image _ w (off_line hn ha hba.symm)
  obtain ⟨hc',ht⟩ := mem_filter.mp hc
  have hac : a ≠ c := by
    intro e
    exact ht (by simp [← e,turn,det])
  have hbc : b ≠ c := by
    intro e
    apply ht
    simp [← e,turn,det]
    ring
  refine ⟨a,ha,b,hb',c,hc',hba.symm,hac,hbc,ht,hmax _ hc',
    hmax' _ (mem_erase.mpr ⟨hac.symm,hc'⟩),?_⟩
  intro x hx
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  by_contra h
  exact hw.not_ge (hmax'' x (mem_filter.mpr ⟨hx,h⟩))

theorem parts (V : Finset ℂ) (w : ℂ → ℕ) (r : ℕ) :
    (∑ x∈V, min (w x) r) + (∑ x∈V, (w x-r)) = ∑ x∈V, w x := by
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by omega)

/-- Conditional on Ungar's unweighted inequality on the subsets of V. -/
theorem weighted (hn : ¬Collinear ℝ (V : Set ℂ)) (hu : unweighted V) (hm : capacity V w M) :
    8*(∑ x∈V, w x) ≤ 5*(∑ d∈codes V, M d) := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ht,h₁,h₂,hh⟩ := heavy_triangle hn w
  have hl := low hm hu ha hb hc hab hac ht h₁ h₂
  have hr := high hm ha hb hc hab ht h₁ h₂ hh
  have hp := parts V w (w c)
  have hq := parts (codes V) M (2*w c)
  have hh' := triangle_mass hm ha hb hc hab hac hbc ht
  omega

end Occupancy
end Directions
