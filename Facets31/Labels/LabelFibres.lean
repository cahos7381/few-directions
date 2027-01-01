/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelGain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}

def line (t : ℂ) := (Submodule.span ℚ ({t} : Set ℂ)).toAddSubgroup

theorem own (t : ℂ) : t∈line t := Submodule.subset_span (Set.mem_singleton t)

theorem line_mul (ha : a≠0) : a*x∈line (a*t) ↔ x∈line t := by
  change a*x ∈ Submodule.span ℚ ({a*t} : Set ℂ) ↔ x ∈ Submodule.span ℚ ({t} : Set ℂ)
  rw [Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  simp only [←mul_smul_comm,mul_right_inj' ha]

theorem flag {ι : Type*} {v : ι → ℂ} (hv : LinearIndependent ℚ v) (A : Finset ℂ)
    (s : Finset ι) : ∑ i∈s, entropy A (line (v i)) ≤ (A.card:ℝ)*log A.card := by
  simpa only [Dimension.flat,Set.image_singleton,line] using Dimension.flag hv A s

theorem image_size {f : ℂ → ℂ} (hf : Function.Injective f)
    (h : ∀ y x, f y - f x = a*(y-x)) (ha : a≠0) (t x : ℂ) :
    size (A.image f) (line (a*t)) (f x) = size A (line t) x := by
  have he : cell (A.image f) (line (a*t)) (f x) = (cell A (line t) x).image f := by
    ext z
    simp only [member,mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      rw [h,line_mul ha] at hz
      exact ⟨y,⟨hy,hz⟩,rfl⟩
    rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,by rw [h,line_mul ha];exact hz⟩
  rw [size,size,he,card_image_of_injective _ hf]

theorem transport {f : ℂ → ℂ} (hf : Function.Injective f)
    (h : ∀ y x, f y - f x = a*(y-x)) (ha : a≠0) (hs : A.image f ⊆ B) (t : ℂ) :
    (∀ x∈A, log (size A (line t) x) ≤ log (size B (line (a*t)) (f x))) ∧
    (∑ x∈A, (log (size B (line (a*t)) (f x))-log (size A (line t) x))) ≤
      (B.card:ℝ)-A.card := by
  constructor
  · intro x hx
    apply log_le_log (size_pos _ hx)
    rw [←image_size hf h ha t x]
    exact size_mono hs _ _
  have hg := log_gain hs (line (a*t))
  rw [card_image_of_injective _ hf,sum_image hf.injOn] at hg
  simp_rw [image_size hf h ha] at hg
  exact hg


end Label

end ComplexGap

end Directions.Critical
