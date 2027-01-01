/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexSymmetry

/-!
# The smallest odd critical configuration

Normalize two independent spokes to the real and imaginary axes. Four
directions force both opposite points to be the negatives of their partners.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Critical

variable {P : Finset ℂ} {o : ℂ} {r s t u : ℝ}

theorem normalize_spokes (h : Critical P) (ho : Balanced P o) :
    ∃ F : PlaneMap, F o = 0 ∧ (1:ℂ) ∈ P.image F ∧ I ∈ P.image F ∧
      ∃ r s : ℝ, r < 0 ∧ s < 0 ∧ r • (1:ℂ) ∈ P.image F ∧ s • I ∈ P.image F := by
  obtain ⟨x, hx⟩ := Occupancy.off_line h.noncol ho.mem
    (show o ≠ o+1 by simp)
  obtain ⟨hx, ht⟩ := mem_filter.mp hx
  have hox : o ≠ x := fun he => ht (by simp [← he,turn,det])
  obtain ⟨y, hy⟩ := Occupancy.off_line h.noncol ho.mem hox
  obtain ⟨hy, hn⟩ := mem_filter.mp hy
  let L := changeAxes (x-o).re (y-o).re (x-o).im (y-o).im o.re o.im
    (by rw [mul_comm (y-o).re]; exact hn)
  have h₀ : L.symm o = 0 := L.symm_apply_eq.mpr (by apply Complex.ext <;> simp [L])
  have h₁ : L.symm x = 1 := L.symm_apply_eq.mpr (by apply Complex.ext <;> simp [L])
  have hi : L.symm y = I := L.symm_apply_eq.mpr (by apply Complex.ext <;> simp [L])
  have hx₁ : (1:ℂ) ∈ P.image L.symm := h₁ ▸ mem_image_of_mem L.symm hx
  have hyi : I ∈ P.image L.symm := hi ▸ mem_image_of_mem L.symm hy
  have hb := (ho.image L.symm).median
  rw [h₀] at hb
  obtain ⟨v,hv,r,hr,he⟩ := hb.opp hx₁ one_ne_zero
  obtain ⟨w,hw,s,hs,hf⟩ := hb.opp hyi I_ne_zero
  simp only [sub_zero] at he hf
  exact ⟨L.symm,h₀,hx₁,hyi,r,s,hr,hs,he ▸ hv,hf ▸ hw⟩

namespace Spokes

private def cross (r s : ℝ) := code (r • (1:ℂ) - s • I)

private theorem apart (hr : r ≠ 0) (s : ℝ) : r • (1:ℂ) ≠ s • I := by
  intro he
  exact hr (by simpa using congrArg Complex.re he)

private theorem cross_mem (hr : r ≠ 0) (hx : r • (1:ℂ) ∈ P) (hy : s • I ∈ P) :
    cross r s ∈ codes P := code_sub_mem hx hy (apart hr s)

private theorem cross_eq (hr : r ≠ 0) (ht : t ≠ 0) :
    cross r s = cross t u ↔ r*u = t*s := by
  rw [cross,cross,code_eq_iff_det (sub_ne_zero.mpr (apart hr s))
    (sub_ne_zero.mpr (apart ht u))]
  simp [det]
  constructor <;> intro h <;> linarith

private theorem cross_ne_one (hr : r ≠ 0) (hs : s ≠ 0) : cross r s ≠ code 1 := by
  rw [cross, Ne, code_eq_iff_det (sub_ne_zero.mpr (apart hr s)) one_ne_zero]
  simp [det,hs]

private theorem cross_ne_i (hr : r ≠ 0) (s : ℝ) : cross r s ≠ code I := by
  rw [cross, Ne, code_eq_iff_det (sub_ne_zero.mpr (apart hr s)) I_ne_zero]
  simp [det,hr]

private theorem four (h₀ : (0:ℂ) ∈ P) (h₁ : (1:ℂ) ∈ P) (hi : I ∈ P) (hr : r < 0)
    (hx : r • (1:ℂ) ∈ P) :
    ({code 1,code I,cross 1 1,cross r 1} : Finset ℂ) ⊆ codes P ∧
    ({code 1,code I,cross 1 1,cross r 1} : Finset ℂ).card = 4 := by
  have ha : code 1 ∈ codes P := by simpa using code_sub_mem h₁ h₀ one_ne_zero
  have hb : code I ∈ codes P := by simpa using code_sub_mem hi h₀ I_ne_zero
  have hc : cross 1 1 ∈ codes P := cross_mem one_ne_zero (by simpa) (by simpa)
  have hd : cross r 1 ∈ codes P := cross_mem hr.ne hx (by simpa)
  have h₁i : code 1 ≠ code I := by
    rw [Ne,code_eq_iff_det one_ne_zero I_ne_zero]
    simp [det]
  have hcd : cross 1 1 ≠ cross r 1 := by
    rw [Ne,cross_eq one_ne_zero hr.ne]; intro he; linarith
  refine ⟨insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))),?_⟩
  rw [card_insert_of_notMem (by
    simp [h₁i,(cross_ne_one one_ne_zero one_ne_zero).symm,(cross_ne_one hr.ne one_ne_zero).symm]),
    card_insert_of_notMem (by simp [(cross_ne_i one_ne_zero 1).symm,(cross_ne_i hr.ne 1).symm]),
    card_pair hcd]

private theorem square (h₀ : (0:ℂ) ∈ P) (h₁ : (1:ℂ) ∈ P) (hi : I ∈ P) (hr : r < 0)
    (hs : s < 0) (hx : r • (1:ℂ) ∈ P) (hy : s • I ∈ P) (hm : (codes P).card ≤ 4) :
    r = -1 ∧ s = -1 := by
  obtain ⟨hsub,hc⟩ := four h₀ h₁ hi hr hx
  have he := eq_of_subset_of_card_le hsub (hm.trans hc.ge)
  have test (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
      (ha' : a • (1:ℂ) ∈ P) (hb' : b • I ∈ P) : a=b ∨ a=r*b := by
    have hmem := cross_mem ha ha' hb'
    rw [← he] at hmem
    simpa only [mem_insert,mem_singleton,cross_ne_one ha hb,cross_ne_i ha b,
      false_or,cross_eq ha one_ne_zero,cross_eq ha hr.ne,mul_one,one_mul] using hmem
  have hrs := (test 1 s one_ne_zero hs.ne (by simpa) hy).resolve_left (by linarith)
  have heq := (test r s hr.ne hs.ne hx hy).resolve_right (by nlinarith)
  subst s
  have hr₁ : r = -1 := by nlinarith
  exact ⟨hr₁,hr₁⟩

end Spokes

open Spokes

theorem five_le (h : Critical P) : 5 ≤ P.card := by
  obtain ⟨o,ho,_⟩ := h.center
  obtain ⟨F,h₀,h₁,hi,r,_,hr,_,hx,_⟩ := h.normalize_spokes ho
  obtain ⟨hs,hc⟩ := four (h₀ ▸ mem_image_of_mem F ho.mem) h₁ hi hr hx
  have hl := card_le_card hs
  rw [hc,card_codes_affine,← card_lines] at hl
  have := h.count
  omega

theorem five_chart (h : Critical P) (ho : Balanced P o) (hn : P.card = 5) :
    ∃ F : PlaneMap, F o = 0 ∧ (P.erase o).image F = roots 4 := by
  obtain ⟨F,h₀,h₁,hi,r,s,hr,hs,hx,hy⟩ := h.normalize_spokes ho
  obtain ⟨rfl,rfl⟩ := square (h₀ ▸ mem_image_of_mem F ho.mem) h₁ hi hr hs hx hy
    (by rw [card_codes_affine,← card_lines,h.exact_count,hn])
  simp only [neg_one_smul] at hx hy
  let A : Finset ℂ := {1,-1,I,-I}
  have hc : A.card = 4 := by
    unfold A
    rw [card_insert_of_notMem (by norm_num [Complex.ext_iff]),
      card_insert_of_notMem (by norm_num [Complex.ext_iff]),card_pair (by norm_num [Complex.ext_iff])]
  have hu : A ⊆ roots 4 := by
    intro z hz
    rw [mem_roots (by decide : 0 < 4)]
    simp only [A,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>
      rw [show (4:ℕ) = 2*2 by decide,pow_mul] <;> norm_num [I_sq]
  have ha : A ⊆ P.image F :=
    insert_subset h₁ (insert_subset hx (insert_subset hi (singleton_subset_iff.mpr hy)))
  have hz : (0:ℂ) ∉ A := by simp [A,Complex.ext_iff]
  have he : A = roots 4 := eq_of_subset_of_card_le hu (by rw [hc,card_roots (by decide : 0<4)])
  refine ⟨F,h₀,?_⟩
  rw [← he,image_erase F.injective,h₀]
  exact (eq_of_subset_of_card_le (show A ⊆ (P.image F).erase 0 from fun x hx =>
    mem_erase.mpr ⟨fun h => hz (h ▸ hx),ha hx⟩) (by
      rw [card_erase_of_mem (h₀ ▸ mem_image_of_mem F ho.mem),
        card_image_of_injective _ F.injective,hn,hc])).symm

end Directions.Critical
