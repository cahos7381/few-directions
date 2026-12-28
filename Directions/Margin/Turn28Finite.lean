module

public import Directions.Margin.Turn28Unit

/-!
# Rotation of a finite sample and the associated directions
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.Turn28

open BandGap BandGap.Sift Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {P : Finset ℂ} {p u : ℂ} {C α : ℝ} {φ : ℕ → ℕ}


def push (u : ℂ) (P : Finset ℂ) := P.image fun x => u*x

theorem card (hu : ‖u‖ = 1) (P : Finset ℂ) : (push u P).card = P.card :=
  card_image_of_injective _ (injective hu)

theorem lines_card (hu : ‖u‖ = 1) (P : Finset ℂ) :
    (lines (push u P)).card = (lines P).card :=
  card_lines_affine (multiplyBy u (ne_zero hu)) P

theorem nochief (hu : ‖u‖ = 1) (hn : ¬Chief P 2) : ¬Chief (push u P) 2 :=
  fun h => hn (ViewPencils.pull_chief (multiplyBy u (ne_zero hu)) h)

theorem norm (hu : ‖u‖ = 1) (p : ℂ) : ‖u*p‖ = ‖p‖ := by rw [norm_mul,hu,one_mul]

theorem bounded (hu : ‖u‖ = 1) (hb : ∀ p ∈ P, ‖p‖ ≤ B) :
    ∀ p ∈ push u P, ‖p‖ ≤ B := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact (norm hu p).trans_le (hb p hp)

theorem codes_push (hu : ‖u‖ = 1) (P : Finset ℂ) :
    codes (push u P) = push (u^2) (codes P) := by
  ext d
  rw [mem_codes,push,push,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hne,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine ⟨_,code_sub_mem ha hb (ne_of_apply_ne (fun z => u*z) hne),?_⟩
    rw [← mul_sub, code_mul, code_unit hu]
  rintro ⟨d,hd,rfl⟩
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,(injective hu).ne hne,?_⟩
  rw [← mul_sub,code_mul, code_unit hu]

theorem regular (hu : ‖u‖ = 1) (hg : General P) (hn : ∀ d ∈ codes P, u^2 * d ≠ -1) :
    Regular (push u P) := by
  refine ⟨hg.image_affine (multiplyBy u (ne_zero hu)),?_⟩
  intro x hx y hy he
  by_contra h
  have hm := code_sub_mem (P := push u P) hx hy h
  rw [codes_push hu] at hm
  obtain ⟨d,hd,hd'⟩ := mem_image.mp hm
  apply hn d hd
  rw [hd',code_eq_neg_one_iff (sub_ne_zero.mpr h),sub_re,he,sub_self]

theorem disk (hu : ‖u‖ = 1) (hc : Frost.DiskCount P C α) :
    Frost.DiskCount (push u P) C α := by
  intro z t ht
  obtain ⟨x,rfl⟩ := (multiplyBy u (ne_zero hu)).surjective z
  rw [multiplyBy_apply,card hu,push,Finset.filter_image,card_image_of_injective _ (injective hu)]
  simp only [← mul_sub,norm hu]
  exact hc x t ht

end Directions.Turn28
