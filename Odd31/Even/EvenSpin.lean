/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenArmCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace ShortAsym

def spin (a : ℝ) : PlaneMap := changeAxes 0 1 (-1) (-a) 0 0 (by norm_num)

theorem spin_zero (a : ℝ) : spin a 0 = 0 := by apply Complex.ext <;> simp [spin]
theorem spin_one (a : ℝ) : spin a 1 = -I := by apply Complex.ext <;> simp [spin]
theorem spin_two (a : ℝ) : spin a (-I) = a • I-1 := by apply Complex.ext <;> simp [spin]

theorem spin_axes : Tripod.axes.image (spin 1) = Tripod.axes := by
  have h₁ : spin 1 (I-1) = 1 := by apply Complex.ext <;> norm_num [spin]
  rw [Tripod.axes,image_insert,image_insert,image_singleton,spin_one,spin_two,one_smul,h₁]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem one_orbit {t : ℝ}
    (hx : ∀ x ∈ P, pointOrbit (arms t P) x=pointOrbit (arms t P) 1)
    (hh : 1 ∈ P) :
    (P.image (pointOrbit (arms t P))).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨pointOrbit (arms t P) 1,?_⟩
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
    exact mem_singleton.mpr (hx _ hx')
  exact singleton_subset_iff.mpr (mem_image_of_mem _ hh)

theorem fano_orbits : orbitCount (triangle 2)=3 := by
  rw [triangle,(tri_good (by norm_num : (1:ℝ)<2)).orbit_count (by norm_num)]
  have he : tri 2=Tripod.axes := by norm_num [tri,Tripod.axes]
  rw [he]
  have h₁ := orbit_of_map (spin_zero _) spin_axes (spin_one 1) 2
  have h₂ := orbit_of_map (spin_zero _) spin_axes (spin_two 1) 2
  rw [one_smul] at h₂
  have hu : (Tripod.axes.image (pointOrbit (arms 2 Tripod.axes))).card = 1 := by
    apply one_orbit _ Tripod.axes_one
    intro x hx
    rcases Tripod.axes_cases hx with rfl|rfl|rfl
    · rfl
    · exact h₁.symm
    exact (h₁.trans h₂).symm
  rw [hu]

theorem pentagon_spin : (pent g).image (spin g)=pent g := by
  have h₁ : spin g (g • I-1)=g • (1-I) := by
    apply Complex.ext <;> simp [spin]; nlinarith [g_sq]
  have h₂ : spin g (g • (1-I))=I-g • (1:ℂ) := by
    apply Complex.ext <;> simp [spin]; nlinarith [g_sq]
  have h₃ : spin g (I-g • (1:ℂ))=1 := by apply Complex.ext <;> simp [spin]
  rw [pent,image_insert,image_insert,image_insert,image_insert,image_singleton,spin_one,spin_two,
    h₁,h₂,h₃]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem pent_orbits : orbitCount (pentagram g)=3 := by
  rw [pentagram,(pent_good g_pos).orbit_count (by linarith [g_pos])]
  have h₁ := orbit_of_map (spin_zero _) pentagon_spin (spin_one g) (g+1)
  have h₂ := h₁.trans (orbit_of_map (spin_zero _) pentagon_spin (spin_two g) (g+1))
  have h₃ := h₂.trans (orbit_of_map (spin_zero _) pentagon_spin
    (show spin g (g • I-1)=g • (1-I) by
      apply Complex.ext <;> simp [spin]; nlinarith [g_sq]) (g+1))
  have h₄ := h₃.trans (orbit_of_map (spin_zero _) pentagon_spin
    (show spin g (g • (1-I))=I-g • (1:ℂ) by
      apply Complex.ext <;> simp [spin]; nlinarith [g_sq]) (g+1))
  have hu : ((pent g).image (pointOrbit (arms (g+1) (pent g)))).card = 1 := by
    apply one_orbit _ (by simp [pent])
    intro x hx
    simp only [pent,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact h₁.symm
    · exact h₂.symm
    · exact h₃.symm
    exact h₄.symm
  rw [hu]

end ShortAsym

end Directions.Critical
