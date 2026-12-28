module

public import Directions.Reduction.OccupancySix

/-!
# A bridge between two strictly separated sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

def ordinate (u : ℂ) (r : ℝ) (x : ℂ) := det (I*u) x - r * det u x

theorem slope_le {r : ℝ} (hab : det u a < det u b) :
    slope u a b ≤ r ↔ ordinate u r b ≤ ordinate u r a := by
  rw [slope,(linear u).map_sub,(linear (I*u)).map_sub,div_le_iff₀ (sub_pos.mpr hab)]
  unfold ordinate
  constructor <;> intro h <;> linarith

theorem le_slope {r : ℝ} (hab : det u a < det u b) :
    r ≤ slope u a b ↔ ordinate u r a ≤ ordinate u r b := by
  rw [slope,(linear u).map_sub,(linear (I*u)).map_sub,le_div_iff₀ (sub_pos.mpr hab)]
  unfold ordinate
  constructor <;> intro h <;> linarith

theorem bridge (hv : V.Nonempty) (hs : S.Nonempty)
    (h : ∀ a ∈ V, ∀ b ∈ S, det u a < det u b) :
    ∃ a∈V, ∃ b∈S, ∀ x∈V, ∀ y∈S, slope u a y ≤ slope u a b ∧ slope u a b ≤ slope u x b := by
  choose f hf hmax using fun x => exists_max_image S (slope u x) hs
  obtain ⟨a,ha,hmin⟩ := exists_min_image V (fun x => slope u x (f x)) hv
  refine ⟨a,ha,f a,hf a,fun x hx y hy => ⟨hmax _ _ hy,?_⟩⟩
  rw [le_slope (h x hx _ (hf a))]
  exact ((le_slope (h x hx _ (hf x))).mp (hmin x hx)).trans
    (((slope_le (h a ha _ (hf x))).mp (hmax a _ (hf x))).trans
      ((le_slope (h a ha _ (hf a))).mp le_rfl))

theorem slope_code (hab : det u a < det u b) (hxy : det u x < det u y) :
    slope u a b = slope u x y ↔ code (b-a) = code (y-x) := by
  have ha : 0 < det u (b-a) := by rw [(linear u).map_sub];exact sub_pos.mpr hab
  have hx : 0 < det u (y-x) := by rw [(linear u).map_sub];exact sub_pos.mpr hxy
  have h₁ : b ≠ a := (ne_of_apply_ne (det u) hab.ne).symm
  have h₂ : y ≠ x := (ne_of_apply_ne (det u) hxy.ne).symm
  have hu : u ≠ 0 := by
    intro e
    simp [e,det] at ha
  have he : det (I*u) (y-x) * det u (b-a) - det (I*u) (b-a) * det u (y-x) =
      normSq u * det (b-a) (y-x) := by
    simp only [det,I_mul_re,I_mul_im,normSq_apply]
    ring
  rw [slope,slope,div_eq_div_iff ha.ne' hx.ne',eq_comm,← sub_eq_zero,he,
    mul_eq_zero,or_iff_right (normSq_pos.mpr hu).ne',
    code_eq_iff_det (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)]

end Occupancy
end Directions
