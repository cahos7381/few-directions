/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNReciprocal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! An affine move takes the normalized neighbourhood relation
exactly to itself. The two endpoint log gains control its variation. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}
variable {f : ℂ → ℂ}

theorem image_num (hf : Function.Injective f) (he : ∀ y x, f y-f x=a*(y-x)) (ha : a≠0)
    (A : Finset ℂ) (S : Set ℂ) (t x : ℂ) : num (A.image f) S (a*t) (f x)=num A S t x := by
  have hu : zone (A.image f) S (a*t) (f x) = (zone A S t x).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hh⟩ := mem_zone.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [he,mul_div_mul_left _ _ ha] at hh
      exact mem_image.mpr ⟨y,mem_zone.mpr ⟨hy,hh⟩,rfl⟩
    intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,hh⟩ := mem_zone.mp hy
    exact mem_zone.mpr ⟨mem_image_of_mem _ hy,by rw [he,mul_div_mul_left _ _ ha];exact hh⟩
  rw [num,num,hu,card_image_of_injective _ hf]

variable (h : Cover K u ρ D c m T)

theorem num_transport (hf : Function.Injective f)
    (he : ∀ y x, f y-f x=a*(y-x)) (ha : a≠0) (hs : A.image f ⊆ B) (t : ℂ) :
    (∀ x∈A, log (num A h.S t x) ≤ log (num B h.S (a*t) (f x))) ∧
    (∑ x∈A, (log (num B h.S (a*t) (f x))-log (num A h.S t x))) ≤
      (D:ℝ)*((B.card:ℝ)-A.card) := by
  constructor
  · intro x hx
    apply log_le_log (num_pos h.zero _ hx)
    rw [←image_num hf he ha A h.S t x]
    exact num_mono hs _ _ _
  have hg := log_gain h hs (a*t)
  rw [card_image_of_injective _ hf,sum_image hf.injOn] at hg
  simp_rw [image_num hf he ha] at hg
  exact hg

theorem gain_transport (hf : Function.Injective f)
    (he : ∀ y x, f y-f x=a*(y-x)) (ha : a≠0) (hs : A.image f ⊆ B) (t : ℂ) :
    (∑ x∈A, |gain B h.S u m (a*t) (f x)-gain A h.S u m t x|) ≤
      2*D*((B.card:ℝ)-A.card) := by
  obtain ⟨hv,hv'⟩ := num_transport h hf he ha hs t
  obtain ⟨hu,hu'⟩ := num_transport h hf he ha hs (u^m*t)
  rw [mul_assoc,two_mul]
  refine le_trans ?_ (add_le_add hu' hv')
  rw [←sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [gain,gain,mul_left_comm (u^m) a,abs_sub_le_iff]
  constructor <;> linarith only [hu x hx,hv x hx]

end Directions.Critical.ComplexGap.Mixed.Neigh
