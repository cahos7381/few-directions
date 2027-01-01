/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenSpin
public import Odd31.Even.EvenFix

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace Tripod
open ShortAsym

variable {q t c u v : ℝ}

theorem coeff_of_axis (hc : c ≠ 0) (hm : c • (1:ℂ) ∈ shape q t) : c ∈ coeffs q t := by
  rcases mem_shape.mp hm with he|⟨y,hy,a,ha,he⟩
  · exact (smul_ne_zero hc one_ne_zero he).elim
  rw [(axes_eq axes_one hy hc he).2]
  exact ha

theorem Valid.max_coeff (h : Valid q t) (hc : c ∈ coeffs q t) : |c| ≤ t*q := by
  have ht := zero_lt_one.trans h.scale
  have hq := zero_lt_one.trans h.grow
  have ha := lt_mul_of_one_lt_left hq h.scale
  have hb := lt_mul_of_one_lt_right ht h.grow
  rcases mem_coeffs.mp hc with rfl|rfl|rfl|rfl
  · rw [abs_one]
    exact (h.grow.trans ha).le
  · rw [abs_of_pos hq]
    exact ha.le
  · rw [abs_neg,abs_of_pos ht]
    exact hb.le
  rw [abs_neg,abs_of_pos (mul_pos ht hq)]

theorem Valid.on_axis (h : Valid q t) (he : (shape q t).image F=shape q t)
    (hf : F 1=c • (1:ℂ)) : c = 1 := by
  have h₀ := h.affine_zero h he
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul,←h₀] at hf
    exact one_ne_zero (F.injective hf)
  have hc : c ∈ coeffs q t :=
    coeff_of_axis hn (hf ▸ (he ▸ mem_image_of_mem F (shape_axis axes_one)))
  have hv : -(t*q) ∈ coeffs q t := mem_coeffs.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hm : F ((-(t*q)) • (1:ℂ)) ∈ shape q t :=
    he ▸ mem_image_of_mem F (shape_smul axes_one hv)
  rw [fixed_smul h₀,hf,smul_smul] at hm
  have hu := h.max_coeff (coeff_of_axis (mul_ne_zero (h.coeff_nz hv) hn) hm)
  have ht := zero_lt_one.trans h.scale
  have hq := zero_lt_one.trans h.grow
  have hp := mul_pos ht hq
  rw [abs_mul,abs_neg,abs_of_pos hp] at hu
  have hh : |c| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rwa [mul_one]
  rcases mem_coeffs.mp hc with hh'|rfl|rfl|rfl
  · exact hh'
  · rw [abs_of_pos hq] at hh
    exact (h.grow.not_ge hh).elim
  · rw [abs_neg,abs_of_pos ht] at hh
    exact (h.scale.not_ge hh).elim
  rw [abs_neg,abs_of_pos hp] at hh
  exact ((one_lt_mul_of_lt_of_le h.scale h.grow.le).not_ge hh).elim

theorem Valid.orbit_inj (h : Valid q t) (hu : u ∈ coeffs q t) (_hv : v ∈ coeffs q t)
    (he : pointOrbit (shape q t) (u • (1:ℂ)) = pointOrbit (shape q t) (v • (1:ℂ))) :
    u=v := by
  obtain ⟨F,hF,hx⟩ := pointOrbit_eq.mp he
  have h₀ := h.affine_zero h hF
  rw [fixed_smul h₀] at hx
  have he : F 1 = (v/u) • (1:ℂ) := by
    apply smul_right_injective ℂ (h.coeff_nz hu)
    dsimp only
    rw [hx,smul_smul,mul_div_cancel₀ _ (h.coeff_nz hu)]
  exact (div_eq_one_iff_eq (h.coeff_nz hu)).mp (h.on_axis hF he) |>.symm

theorem spin_shape (q t : ℝ) : (shape q t).image (spin 1) = shape q t := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases mem_shape.mp hw with rfl|⟨x,hx,a,ha,rfl⟩
    · rw [spin_zero]
      exact shape_zero
    rw [fixed_smul (spin_zero _)]
    exact shape_smul (spin_axes ▸ mem_image_of_mem _ hx) ha
  rw [card_image_of_injective _ (spin 1).injective]

theorem orbit_base (q t c : ℝ) (hx : x ∈ axes) :
    pointOrbit (shape q t) (c • (1:ℂ)) = pointOrbit (shape q t) (c • x) := by
  have hu (u v : ℂ) (he : spin 1 u=v) :
      pointOrbit (shape q t) (c • u) = pointOrbit (shape q t) (c • v) :=
    pointOrbit_eq.mpr ⟨_,spin_shape _ _,by rw [fixed_smul (spin_zero _),he]⟩
  have ha := hu _ _ (spin_one 1)
  have hb := hu _ _ (spin_two 1)
  rw [one_smul] at hb
  rcases axes_cases hx with rfl|rfl|rfl
  · rfl
  · exact ha
  exact ha.trans hb

theorem Valid.orbits (h : Valid q t) : orbitCount (shape q t)=5 := by
  let f := pointOrbit (shape q t)
  let g := fun a : ℝ => f (a • (1:ℂ))
  have he : (shape q t).image f = insert (f 0) ((coeffs q t).image g) := by
    ext A
    constructor
    · intro hA
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hA
      rcases mem_shape.mp hz with rfl|⟨x,hx,a,ha,rfl⟩
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image.mpr ⟨a,ha,orbit_base _ _ _ hx⟩)
    intro hA
    rcases mem_insert.mp hA with rfl|hA
    · exact mem_image_of_mem _ shape_zero
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact mem_image_of_mem f (shape_smul axes_one ha)
  have hn : f 0 ∉ (coeffs q t).image g := by
    intro hh
    obtain ⟨a,ha,he⟩ := mem_image.mp hh
    obtain ⟨F,hF,hx⟩ := pointOrbit_eq.mp he.symm
    exact smul_ne_zero (h.coeff_nz ha) one_ne_zero (hx.symm.trans (h.affine_zero h hF))
  have hi : Set.InjOn g (↑(coeffs q t) : Set ℝ) := fun _ hx _ hy => h.orbit_inj hx hy
  change ((shape q t).image f).card=5
  rw [he,card_insert_of_notMem hn,card_image_of_injOn hi,h.coeffs_card]

end Tripod

open ShortAsym

theorem asymmetric_orbitCounts : asymmetric.map orbitCount = [3,5,7,3,5,5,5] := by
  simp only [asymmetric,List.map_cons,List.map_nil,fano_orbits,kite_orbits,spike_orbits,
    pent_orbits,golden.2.2.orbits,cubic.2.2.orbits,last.2.2.orbits]

end Directions.Critical
