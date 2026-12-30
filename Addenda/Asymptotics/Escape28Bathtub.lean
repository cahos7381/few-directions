module

public import Addenda.Asymptotics.Escape28Select

/-!
# The outermost pieces maximize the two signed distance terms
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {W a b r z x t : ℝ} {μ P Q : Measure ℝ}

theorem maximize [IsFiniteMeasure μ] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hs : μ ≤ P+Q) (hm : mass μ = mass P) (f : ℝ → ℝ) (k : ℝ)
    (hp : Integrable f P) (hq : Integrable f Q)
    (ha : ∀ᵐ x ∂P, k ≤ f x) (hb : ∀ᵐ x ∂Q, f x ≤ k) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂P := by
  let g := fun x => max (f x-k) 0
  have hg (ν : Measure ℝ) [IsFiniteMeasure ν] (hi : Integrable f ν) : Integrable g ν :=
    (hi.sub (integrable_const k)).sup (integrable_const (0:ℝ))
  have hi := (hp.add_measure hq).mono_measure hs
  have hh := integral_mono_measure hs (show 0 ≤ᵐ[P+Q] g from
    Eventually.of_forall fun _ => le_max_right _ _) (hg _ (hp.add_measure hq))
  have h₁ : g =ᵐ[P] fun x => f x - k := ha.mono fun _ hx => max_eq_left (sub_nonneg.mpr hx)
  have h₂ : g =ᵐ[Q] fun _ => (0:ℝ) := hb.mono fun _ hx => max_eq_right (sub_nonpos.mpr hx)
  have he := (integral_mono (hi.sub (integrable_const k)) (hg _ hi)
    (fun _ => le_max_left _ _)).trans hh
  simp only [Pi.sub_apply] at he
  rw [integral_add_measure (hg _ hp) (hg _ hq),integral_congr_ae h₁,integral_congr_ae h₂,
    integral_zero,add_zero,integral_sub hp (integrable_const _),integral_sub hi (integrable_const _),
    integral_const,integral_const,smul_eq_mul,smul_eq_mul] at he
  unfold mass at hm
  rw [hm] at he
  linarith only [he]

theorem first_lower [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hs : μ ≤ chord W) (hm : mass μ = H W z) :
    H W z-A W z ≤ first μ := by
  have hz' : z ≤ 2 := by linarith [hz.2]
  rw [chord,law_add W hz.1 hz'] at hs
  have hh := maximize hs (by rw [hm,law_mass h hz.1,H_zero,sub_zero]) (fun x => -x) (-z)
    (law_int _ (by fun_prop) ..) (law_int _ (by fun_prop) ..)
    ((law_mem ..).mono fun _ hx => neg_le_neg hx.2)
    ((law_mem ..).mono fun _ hx => neg_le_neg hx.1.le)
  rw [integral_neg,integral_neg,neg_le_neg_iff] at hh
  change first (law W 0 z) ≤ first μ at hh
  simpa only [law_first h hz.1,H_zero,show A W 0 = 0 by simp [A],sub_zero] using hh

theorem first_upper [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hs : μ ≤ chord W) (hm : mass μ = H W z) :
    first μ ≤ H W z+A W z := by
  have h₁ : 0 ≤ 2-z := by linarith [hz.2]
  have h₂ : 2-z ≤ 2 := by linarith [hz.1]
  rw [chord,law_add W h₁ h₂,add_comm] at hs
  have hh := maximize hs (by rw [hm,law_mass h h₂,H_symm]; unfold H; ring)
    (fun x => x) (2-z) (law_int _ continuous_id' ..) (law_int _ continuous_id' ..)
    ((law_mem ..).mono fun _ hx => hx.1.le) ((law_mem ..).mono fun _ hx => hx.2)
  apply hh.trans
  change first (law W (2-z) 2) ≤ _
  rw [law_first h h₂,H_symm,A_symm]
  exact le_of_eq (by unfold H A; ring)

def reach (W r : ℝ) := 2*(2*H W 1+2*H W r)*A W r-8*M W r

theorem chord_integral (h : W ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    (∫ x, G W x ∂law W a b) = cumulative W 0 2 b-cumulative W 0 2 a :=
  primitive h hab _ _ (by unfold G pot A H; fun_prop) (dC W 0 2)

theorem center_max [IsFiniteMeasure μ] (h : W ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hr : z ≤ r) (hr' : r ≤ 1)
    (hs : μ ≤ law W z (2-z)) (hm : mass μ = 2*(H W r-H W z)) :
    energy μ (chord W) ≤ reach W r-reach W z := by
  have h₁ : r ≤ 2-r := by linarith
  have h₂ : 2-r ≤ 2-z := by linarith
  have h₃ : 2-z ≤ 2 := by linarith
  have hc : Continuous (G W) := by unfold G pot A H; fun_prop
  have he : energy μ (chord W) = ∫ x, G W x ∂μ := by
    apply integral_congr_ae
    exact (zone (hs.trans (law_sub W hz h₃))).mono fun _ hx => chord_value h ⟨hx.1.le,hx.2⟩
  have ha := law_int _ hc W z r
  have hb := law_int _ hc W (2-r) (2-z)
  rw [law_add W hr (h₁.trans h₂),law_add W h₁ h₂,add_comm (law W r (2-r)),← add_assoc] at hs
  rw [he]
  apply le_trans (maximize hs _ (G W) (G W r) (ha.add_measure hb) (law_int _ hc ..) _ _)
  · rw [integral_add_measure ha hb,chord_integral h hr,
      chord_integral h h₂]
    exact le_of_eq (by unfold reach cumulative endpoint H A M; ring)
  · rw [mass_add,law_mass h hr,law_mass h h₂,hm,H_symm,H_symm]
    ring
  · rw [ae_add_measure_iff]
    refine ⟨(law_mem ..).mono (fun x hx => G_anti h (hx.2.trans hr') hr' hx.2),
      (law_mem ..).mono (fun x hx => ?_)⟩
    rw [← G_symm W x]
    have hx' : 2-x ≤ r := by linarith [hx.1]
    exact G_anti h (hx'.trans hr') hr' hx'
  · exact (law_mem ..).mono fun _ hx => G_center h hx.1.le hx.2

end Directions.BandGap.Escape28.Radial
