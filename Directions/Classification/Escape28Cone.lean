module

public import Directions.Reduction.BandGapRadiusBound

/-!
# A variable aperture replaces the fixed $8/5$ direction cap

In isotropic position a distant point sees almost all points inside a thin cone.
Regardless of the width of the central cloud in the transverse direction,
another almost full family of directions lies outside this cone.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {R D : ℝ} {x p q u : ℂ} {a : ℕ}

def center (P : Finset ℂ) (R : ℝ) := P.filter (fun z => ‖z‖ ≤ R)

theorem center_sub (P : Finset ℂ) (R : ℝ) : center P R ⊆ P := filter_subset _ _

theorem center_count (hn : Isotropic P) (ha : 0 < a) (hR : 0 < R) (hr : 2 * (a:ℝ) ≤ R^2) :
    (1 - (a:ℝ)⁻¹) * P.card ≤ ((center P R).card:ℝ) := by
  have ht : R^2 * ((P \ center P R).card:ℝ) ≤ 2 * P.card := by
    rw [← total_norm_square hn, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (s := P \ center P R) (g := fun z => ‖z‖^2) ?_).trans ?_
    · intro z hz
      have h := mem_sdiff.mp hz
      have hw : R < ‖z‖ := lt_of_not_ge (fun he => h.2 (mem_filter.mpr ⟨h.1,he⟩))
      exact (sq_le_sq₀ hR.le (norm_nonneg z)).mpr hw.le
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
  have he : ((P \ center P R).card:ℝ) + (center P R).card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (center_sub P R)
  have hl : ((P \ center P R).card:ℝ) ≤ (a:ℝ)⁻¹ * P.card := by
    rw [le_inv_mul_iff₀ (by positivity : (0:ℝ) < a)]
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (P \ center P R).card)]
  linarith

def sector (P : Finset ℂ) (D : ℝ) (u : ℂ) := node (codes P) (2/D) (code u)

theorem exterior (hu : ‖u‖ = 1) (hp : p ∈ P) (hq : q ∈ P) (hD : 0 < D)
    (h : ‖p-q‖ < D * |det u p - det u q|) :
    code (p-q) ∈ codes P \ sector P D u := by
  have hne : p ≠ q := by
    intro he
    simp [he] at h
  refine mem_sdiff.mpr ⟨code_sub_mem hp hq hne, ?_⟩
  intro hc
  have hd : dist (code u) (code (p-q)) ≤ 2 * (1/D) := by
    rw [← mul_div_assoc,mul_one]
    exact (mem_node.mp hc).2
  have hh := height_of_label hu hne hd
  rw [one_div,le_inv_mul_iff₀ hD] at hh
  exact h.not_ge hh

theorem distant (hg : General P) (hx : x ∈ P) (hD : 0 < D) (hR : 0 < R)
    (hr : (D+1)*R < ‖x‖) :
    ∃ u, ‖u‖ = 1 ∧ (center P R).card ≤ (sector P D u).card := by
  have hpos : 0 < ‖x‖ := lt_trans (by positivity) hr
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ hpos.ne']
  have he : code u = code x := code_smul _ (by positivity)
  have hn : x ∉ center P R := by
    intro h
    linarith [(mem_filter.mp h).2, mul_pos hD hR]
  refine ⟨u, hu, ?_⟩
  rw [← card_image_of_injOn (hg.fan_injective hx (center_sub P R) hn)]
  refine card_le_card (image_subset_iff.mpr ?_)
  intro p hp
  have hne : p ≠ x := fun h => hn (h ▸ hp)
  refine mem_node.mpr ⟨code_sub_mem (center_sub P R hp) hx hne, ?_⟩
  have hb := (mem_filter.mp hp).2
  have hc : 2 * ‖p-0‖ ≤ 2/D * ‖p-x‖ := by
    rw [sub_zero, norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith [norm_sub_norm_le x p, mul_le_mul_of_nonneg_left hb hD.le]
  have hd := label_of_short_move (norm_pos_iff.mp hpos).symm hne hc
  rw [code_sub_swap 0 x, sub_zero] at hd
  rw [he]
  exact hd

theorem thin (hg : General P) (hn : Isotropic P) (hp : P.Nonempty)
    (hu : ‖u‖ = 1) (hR : 1 ≤ R) (hD : 8*R ≤ D)
    (hthin : ∀ a ∈ center P R, ∀ b ∈ center P R, det u b - det u a ≤ 1/2) :
    (center P R).card ≤ (codes P \ sector P D u).card := by
  rcases (center P R).eq_empty_or_nonempty with he | ⟨q,hq⟩
  · simp [he]
  obtain ⟨z,hz,ht⟩ := transverse_witness hn hp hu q
  have hgap (p) (h : p ∈ center P R) : ‖p-z‖ < D * |det u p - det u z| := by
    have h₁ := abs_sub_le (det u z) (det u p) (det u q)
    have h₂ : |det u p - det u q| ≤ 1/2 :=
      abs_sub_le_iff.mpr ⟨hthin q hq p h, hthin p h q hq⟩
    rw [abs_sub_comm (det u z) (det u p)] at h₁
    have h₃ : ‖z‖ + 1 < 8 * |det u p - det u z| := by linarith
    linarith [norm_sub_le p z, (mem_filter.mp h).2,
      mul_lt_mul_of_pos_left h₃ (by linarith : 0 < R),
      mul_le_mul_of_nonneg_right hR (norm_nonneg z),
      mul_le_mul_of_nonneg_right hD (abs_nonneg (det u p-det u z))]
  have hz' : z ∉ center P R := by
    intro h
    simpa using hgap z h
  rw [← card_image_of_injOn (hg.fan_injective hz (center_sub P R) hz')]
  exact card_le_card (image_subset_iff.mpr fun p h =>
    exterior hu (center_sub P R h) hz (by linarith) (hgap p h))

end Directions.BandGap.Escape28
