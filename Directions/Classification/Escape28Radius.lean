module

public import Directions.Classification.Escape28Cone

/-!
# Quantitative radius bound throughout the range $m/n<2$
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {R D : ℝ} {x y u : ℂ} {a : ℕ}

theorem wide (hg : General P) (hu : ‖u‖ = 1)
    (ha : 0 < a) (hR : 0 < R) (hD : 16 * a * R ≤ D)
    (ha' : x ∈ center P R) (hb' : y ∈ center P R) (hw : 1/2 < det u y - det u x) :
    (1 - (a:ℝ)⁻¹) * (center P R).card ≤ ((codes P \ sector P D u).card:ℝ) + 1 := by
  have ha₀ : (0:ℝ) < a := by positivity
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hstep : (a:ℝ) * (1 / (4 * a)) = 1/4 := by field_simp
  obtain ⟨X,hX,Y,hY,hxn,hyn,hc,hsep⟩ :=
    gap ha (g := 1 / (4 * a)) (l := det u x + 1/4) (by positivity)
      (center P R) (det u) ⟨x, ha', by linarith⟩ ⟨y, hb', by linarith⟩
  have hA := Subset.trans hX (center_sub P R)
  have hB := Subset.trans hY (center_sub P R)
  have hxy := Occupancy.bridge_lower hg hA hB hxn hyn
    (u := u) (fun p hp q hq => by linarith [hsep p hp q hq, show 0 < 1/(4*(a:ℝ)) by positivity])
  have hsub : Third.crossCodes X Y ⊆ codes P \ sector P D u := by
    intro d h
    obtain ⟨p,hp,q,hq,_,rfl⟩ := Third.mem_cross.mp h
    apply exterior hu (hA hp) (hB hq) hD₀
    have hl := norm_sub_le_of_le (mem_filter.mp (hX hp)).2 (mem_filter.mp (hY hq)).2
    rw [abs_sub_comm]
    have hd := mul_le_mul_of_nonneg_left
      ((hsep p hp q hq).trans (le_abs_self _)) hD₀.le
    have hD' : 4 * R ≤ D * (1/(4*(a:ℝ))) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith
    linarith
  refine hc.trans ?_
  exact_mod_cast hxy.trans (Nat.add_le_add_right (card_le_card hsub) 1)

theorem outlier (hg : General P) (hn : Isotropic P)
    (ha : 2 ≤ a) (hR : 1 ≤ R) (hr : 2 * (a:ℝ) ≤ R^2)
    (hx : x ∈ P) (hfar : (16 * a * R + 1)*R < ‖x‖) :
    (2 - 4 * (a:ℝ)⁻¹) * P.card < (lines P).card := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have ha₀ : 0 < a := by omega
  have hR₀ : 0 < R := by linarith
  let D := 16 * a * R
  have hD : 8 * R ≤ D := by
    unfold D
    linarith [mul_le_mul_of_nonneg_right ha' hR₀.le]
  obtain ⟨u,hu,hfull⟩ := distant hg hx (by linarith : 0 < D) hR₀ hfar
  have ht : (1 - (a:ℝ)⁻¹) * (center P R).card ≤
      ((codes P \ sector P D u).card:ℝ) + 1 := by
    by_cases h : ∀ p ∈ center P R, ∀ q ∈ center P R, det u q - det u p ≤ 1/2
    · have hh : ((center P R).card:ℝ) ≤ ((codes P \ sector P D u).card:ℝ) := by
        exact_mod_cast thin hg hn ⟨x,hx⟩ hu hR hD h
      linarith [show (0:ℝ) ≤ (a:ℝ)⁻¹ * (center P R).card by positivity]
    push Not at h
    obtain ⟨x,ha₁,y,hb₁,hw⟩ := h
    exact wide hg hu ha₀ hR₀ le_rfl ha₁ hb₁ hw
  have hc : ((center P R).card:ℝ) ≤ (sector P D u).card := by exact_mod_cast hfull
  have hs : sector P D u ⊆ codes P := fun _ h => (mem_node.mp h).1
  have he : ((codes P \ sector P D u).card:ℝ) + (sector P D u).card =
      (codes P).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hv := single_le_sum (f := fun z => ‖z‖^2) (fun _ _ => sq_nonneg _) hx
  rw [total_norm_square hn] at hv
  have hx' : R < ‖x‖ := by
    have hd : 0 < D*R := mul_pos (by linarith) hR₀
    change (D+1)*R < ‖x‖ at hfar
    linarith
  have hm : 1 < (a:ℝ)⁻¹ * P.card := by
    rw [lt_inv_mul_iff₀ (by positivity : (0:ℝ) < a)]
    linarith [(sq_lt_sq₀ hR₀.le (norm_nonneg x)).mpr hx']
  rw [card_lines]
  linarith [center_count hn ha₀ hR₀ hr,
    mul_le_mul_of_nonneg_left (show ((center P R).card:ℝ) ≤ P.card by
      exact_mod_cast card_le_card (center_sub P R)) (by positivity : (0:ℝ) ≤ (a:ℝ)⁻¹)]

/-- All cardinalities, including those smaller than the auxiliary integer. -/
theorem radius (hg : General P) (hn : Isotropic P) (ha : 2 ≤ a)
    (hm : ((lines P).card:ℝ) ≤ (2 - 4 * (a:ℝ)⁻¹) * P.card) (x : ℂ) (hx : x ∈ P) :
    ‖x‖ ≤ 33*(a:ℝ)^2 := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  let R := Real.sqrt (2 * (a:ℝ))
  have hR : R^2 = 2 * (a:ℝ) := Real.sq_sqrt (by positivity)
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hR₁ : 1 ≤ R := by nlinarith
  have hR₂ : R ≤ a := by nlinarith
  have hv : ‖x‖ ≤ (16 * a * R + 1)*R :=
    le_of_not_gt fun h => hm.not_gt (outlier hg hn ha hR₁ hR.ge hx h)
  linarith [show (a:ℝ) ≤ (a:ℝ)^2 by nlinarith,
    congrArg (fun t => (a:ℝ)*t) hR]

end Directions.BandGap.Escape28
