module

public import Directions.Margin.Sift27AlignExtract

/-!
# Four cross directions determine all normalized edges under a common homothety
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations
variable {E F : Finset (ℂ × ℂ)} {K D₀ : ℕ} {Q : Finset Five}
variable {f g h : ℂ → ℂ} {i j l : ℂ}
open Wiring.Sectors

def corners (a b y z : ℂ) : Five :=
  (code (y-a),code (y-b),code (z-a),code (z-b),code (y-a))

theorem corners_mem {H : Finset ℂ}
    (h₁ : code (y-a) ∈ H) (h₂ : code (y-b) ∈ H)
    (h₃ : code (z-a) ∈ H) (h₄ : code (z-b) ∈ H) :
    corners a b y z ∈ words H :=
  mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,mem_product.mpr ⟨h₃,mem_product.mpr ⟨h₄,h₁⟩⟩⟩⟩

theorem cross_sum (hc : z-b = k • (y-a)) :
    (y-b)-(a-z) = (1+k) • (y-a) := by
  rw [add_smul,one_smul,← hc]; ring

theorem cross_det (hg : General P) (hf : Frame P a b y z) (hc : z-b = k • (y-a))
    (hs : a+b ≠ y+z) : det (y-b) (a-z) ≠ 0 := by
  have ht : det (y-b) (y-a) ≠ 0 := by
    have h := hg.turn_ne hf.right hf.move hf.left hf.uy.symm hf.xy.symm hf.xu.symm
    rwa [show det (y-b) (y-a) = turn y b a by simp only [turn,det,sub_im,sub_re]; ring]
  have hk : 1+k ≠ 0 := by
    intro he
    have hl := cross_sum hc
    rw [he,zero_smul] at hl
    apply hs
    have h₁ := sub_eq_zero.mp hl
    rw [show a = (y-b)+z by rw [h₁]; ring]
    ring
  intro h
  have hd := congrArg (det (y-b)) (cross_sum hc)
  rw [det_diff,det_vanish,h,sub_zero,det_right] at hd
  exact mul_ne_zero hk ht hd.symm

theorem cross_pin {a' b' : ℂ} (hg : General P) (hf : Frame P a b y z)
    (hf' : Frame P a' b' y' z') (hc : z-b = k • (y-a)) (hc' : z'-b' = k • (y'-a'))
    (hs : a+b ≠ y+z) (he : corners a' b' y' z' = corners a b y z) :
    ∃ t : ℝ, t ≠ 0 ∧ a'-y' = t • (a-y) ∧ b'-y' = t • (b-y) ∧ z'-y' = t • (z-y) := by
  simp only [corners,Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,_⟩ := he
  obtain ⟨t,ht,hscale⟩ := parallel_factor h₁ (sub_ne_zero.mpr hf'.xy.symm)
    (sub_ne_zero.mpr hf.xy.symm)
  have hr : y'-b' - (a'-z') = t • (y-b - (a-z)) := by
    rw [cross_sum hc,cross_sum hc',hscale,smul_comm]
  rw [code_sub_swap z' a',code_sub_swap z a] at h₃
  obtain ⟨hu,hv⟩ := triangle_pin (cross_det hg hf hc hs) h₂ h₃
    (sub_ne_zero.mpr hf'.uy.symm) (sub_ne_zero.mpr hf'.xz) hr
  refine ⟨t,ht,?_,?_,?_⟩
  · rw [← neg_sub y' a',hscale,← smul_neg,neg_sub]
  · rw [← neg_sub y' b',hu,← smul_neg,neg_sub]
  · rw [show z'-y'= - (a'-z') - (y'-a') by ring,hv,hscale,← smul_neg,← smul_sub]
    congr 1; ring

end Directions.BandGap.Sift
