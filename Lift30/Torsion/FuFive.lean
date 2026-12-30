/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSufficient

/-!
# Exactly five complex projective classes at the maximum
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

theorem full_order (hw : IsPrimitiveRoot w 60) (hh : 0 < h)
    (hf : F.Proper) (hm : F.Mixed) (hc : (dom F h).card = 14) :
    ∃ i : Fin 5, ∃ t ∈ roots h, (model w i).image (t*·) = dom F h ∧
      (i = 0 ∧ 30 ∣ h ∨ i ≠ 0 ∧ 60 ∣ h) := by
  obtain ⟨u,v,p,g⟩ := align (graph_sample hf hm) hh hc
  have hg := radii hh g.real g.nz g.off g.size
  obtain ⟨i,s,hs,he,hd⟩ := real_shape hw hh g.real hg
  have hv : Even h := by
    rcases hg with ⟨hd,_⟩|⟨hd,_⟩
    · exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 30) hd)
    exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 60) hd)
  have hn := unit_ne (roots_unit hh g.first)
  refine ⟨i,u⁻¹*s,mul_mem_roots hh (inv_root hh g.first) (sign_in hh hv hs),?_,hd⟩
  calc
    _ = ((model w i).image (s*·)).image (u⁻¹*·) := by rw [image_image]; simp [mul_assoc]
    _ = ((dom F h).image (u*·)).image (u⁻¹*·) := by rw [he,g.domain hh]
    _ = dom F h := by simp [image_image,inv_mul_cancel₀ hn]

theorem rotated_model_extremal (hw : IsPrimitiveRoot w 60) (i : Fin 5) (hh : 0 < h)
    (hu : u ∈ roots h) : Extremal ((model w i).image (u*·)) := by
  have hn := unit_ne (roots_unit hh hu)
  have ht : 0 < 60*h := by omega
  have hu' := roots_mono hh ht (dvd_mul_left h 60) hu
  have ha := (model_roots hw i).trans (roots_mono (by decide) ht (dvd_mul_right 60 h))
  have hh' : (model w i).image (u*·) ⊆ roots (60*h) :=
    image_subset_iff.mpr (fun _ hx => mul_mem_roots ht hu' (ha hx))
  have hc : ((model w i).image (u*·)).card = 14 := by
    rw [card_image_of_injective _ (mul_right_injective₀ hn),model_card hw]
  have g := radius_real hw i
  have hf := scale_proper (pole_proper g.off) (inv_ne_zero hn) (inv_ne_zero hn)
  have hm := scale_mixed (pole_mixed g.nz) (inv_ne_zero hn) (inv_ne_zero hn)
  refine ⟨hc,_,hf,hm,realization ht hh' hc hf hm ?_⟩
  intro x hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,he⟩ := radius_cover hw i x hx'
  refine ⟨u*y,mul_mem_roots ht hu' (ha hy),?_⟩
  rw [Form.scale_iff,inv_mul_cancel_left₀ hn,inv_mul_cancel_left₀ hn,ray_iff]
  exact he

theorem extremal_iff (hw : IsPrimitiveRoot w 60) :
    Extremal A ↔ ∃ i : Fin 5, ∃ t : ℂ, (∃ h : ℕ, 0 < h ∧ t^h = 1) ∧
      (model w i).image (t*·) = A := by
  constructor
  · rintro ⟨hc,F,hf,hm,he⟩
    obtain ⟨h,hh,hd⟩ := realized hf hm
    have ha : A = dom F h := coe_injective (he.symm.trans hd)
    rw [ha] at hc ⊢
    obtain ⟨i,t,ht,hi,_⟩ := full_order hw hh hf hm hc
    exact ⟨i,t,⟨h,hh,(mem_roots hh).mp ht⟩,hi⟩
  rintro ⟨i,t,⟨h,hh,ht⟩,rfl⟩
  exact rotated_model_extremal hw i hh ((mem_roots hh).mpr ht)

/-- Exactly five classes under ordinary complex projective equivalence
for a fixed primitive sixtieth root. -/
theorem five_classes (hw : IsPrimitiveRoot w 60) :
    (∀ i, Extremal (model w i)) ∧
    (∀ i j, Projective (model w i) (model w j) ↔ i = j) ∧
    ∀ A, Extremal A → ∃! i, Projective A (model w i) := by
  refine ⟨model_extremal hw,fun _ _ => projective_iff hw,?_⟩
  intro A hA
  obtain ⟨i,t,⟨h,hh,ht⟩,he⟩ := (extremal_iff hw).mp hA
  have hn := unit_ne (roots_unit hh ((mem_roots hh).mpr ht))
  have hr : Rotated (model w i) A := ⟨_,hn,he⟩
  exact ⟨i,hr.symm.projective,fun j hj => ((projective_iff hw).mp (hr.follow hj)).symm⟩

end Directions.BandGap.Lift.Fu
