module

public import Directions.Occupancy.OccupancyCharge

/-!
# The cost in a fixed direction and an exposed endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

def cost (P V : Finset ℂ) (d a : ℂ) : ℕ :=
  ∑ x ∈ P, if code (x-a)=d then weight V x a else 0

theorem cost_sum (hx : x ∈ P) (ha : a ∈ P) (V : Finset ℂ) :
    ∑ d ∈ codes P, (if code (x-a)=d then weight V x a else 0) = weight V x a := by
  by_cases he : x = a
  · simp [he,weight]
  rw [sum_ite_eq,ite_eq_left (code_sub_mem hx ha he)]

theorem isolate (hg : General P) (ha : a ∈ P) (V : Finset ℂ) (hp : 0 < cost P V d a) :
    ∃ x∈P, x ≠ a ∧ code (x-a)=d ∧ cost P V d a=weight V x a := by
  have h : ∃ x∈P, x ≠ a ∧ code (x-a)=d := by
    by_contra! h
    have : cost P V d a=0 := by
      apply sum_eq_zero
      intro x hx
      by_cases he : x = a
      · simp [he,weight]
      rw [ite_eq_right (h x hx he)]
    omega
  obtain ⟨x,hx,he,hc⟩ := h
  refine ⟨x,hx,he,hc,?_⟩
  rw [cost,sum_eq_single_of_mem x hx,ite_eq_left hc]
  intro y hy hne
  by_cases hya : y = a
  · simp [hya,weight]
  apply ite_eq_right
  intro heq
  exact hg a ha y hy x hx (Ne.symm hya) he.symm hne
    ((collinear_iff_code (Ne.symm hya) he.symm).mpr (heq.trans hc.symm))

theorem cost_le (hg : General P) (ha : a ∈ P) (V : Finset ℂ) (d : ℂ) :
    cost P V d a ≤ 2 := by
  by_cases hp : 0 < cost P V d a
  · obtain ⟨x,-,-,-,h⟩ := isolate hg ha V hp
    rw [h]
    exact weight_le ..
  omega

theorem level_eq (hu : u ≠ 0) (hx : x ≠ a) (hd : code (x-a)=code u) :
    det u x = det u a := by
  have h := (code_eq_iff_det hu (sub_ne_zero.mpr hx)).mp hd.symm
  simp only [det,sub_re,sub_im] at h ⊢
  linarith

theorem top_line (ha : a ∈ V) (hx : x ≠ a) (hu : u ≠ 0)
    (hd : code (x-a)=code u) (h : ∀ b∈V, det u b ≤ det u a) :
    a ∈ supports V x := by
  refine mem_supports.mpr ⟨ha,hx,?_⟩
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hx) hu).mp hd
  have hr' (b : ℂ) : turn x a b = -r * (det u b - det u a) := by
    rw [turn_formula,← neg_sub x a,← hr,show -(r • u)=(-r) • u by simp]
    simp only [det,smul_re,smul_im,smul_eq_mul]
    have := level_eq hu hx hd
    unfold det at this
    linear_combination r * this
  rintro ⟨⟨b,hb,h₁⟩,c,hc,h₂⟩
  rw [hr'] at h₁ h₂
  rcases le_total 0 r with hr0|hr0
  · exact h₁.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr0)
      (sub_nonpos.mpr (h b hb)))
  exact h₂.not_ge (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hr0)
    (sub_nonpos.mpr (h c hc)))

end Occupancy
end Directions
