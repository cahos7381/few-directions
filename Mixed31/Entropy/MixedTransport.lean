/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedInfo

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Absolute block transport is charged to the gains at the two
endpoints of the block, independently of its length. -/

open Fibres Real

variable {A B : Finset ℂ} {x t a : ℂ} {f : ℂ → ℂ}

theorem chain_mul (ha : a≠0) : a*x∈chain (a*t) ↔ x∈chain t := by
  rw [chain,chain,AddSubgroup.mem_zmultiples_iff,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,mul_left_comm _ a,mul_right_inj' ha]

theorem image_size (hf : Function.Injective f)
    (h : ∀ y x, f y - f x = a*(y-x)) (ha : a≠0) (t x : ℂ) :
    size (A.image f) (chain (a*t)) (f x) = size A (chain t) x := by
  have he : cell (A.image f) (chain (a*t)) (f x) = (cell A (chain t) x).image f := by
    ext z
    simp only [member,mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      rw [h,chain_mul ha] at hz
      exact ⟨y,⟨hy,hz⟩,rfl⟩
    rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,by rw [h,chain_mul ha];exact hz⟩
  rw [size,size,he,card_image_of_injective _ hf]

theorem chain_transport (hf : Function.Injective f)
    (h : ∀ y x, f y - f x = a*(y-x)) (ha : a≠0) (hs : A.image f ⊆ B) (t : ℂ) :
    (∀ x∈A, log (size A (chain t) x) ≤ log (size B (chain (a*t)) (f x))) ∧
    (∑ x∈A, (log (size B (chain (a*t)) (f x))-log (size A (chain t) x))) ≤
      (B.card:ℝ)-A.card := by
  constructor
  · intro x hx
    apply log_le_log (size_pos _ hx)
    rw [←image_size hf h ha t x]
    exact Label.size_mono hs _ _
  have hg := Label.log_gain hs (chain (a*t))
  rw [card_image_of_injective _ hf,sum_image hf.injOn] at hg
  simp_rw [image_size hf h ha] at hg
  exact hg

theorem block_transport (hf : Function.Injective f)
    (h : ∀ y x, f y - f x = a*(y-x)) (ha : a≠0) (hs : A.image f ⊆ B) (b m : ℕ) (t : ℂ) :
    (∑ x∈A, |block B b m (a*t) (f x)-block A b m t x|) ≤ 2*((B.card:ℝ)-A.card) := by
  obtain ⟨hu,hu'⟩ := chain_transport hf h ha hs t
  obtain ⟨hv,hv'⟩ := chain_transport hf h ha hs ((b:ℂ)^m*t)
  rw [two_mul]
  refine le_trans ?_ (add_le_add hu' hv')
  rw [←sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [block,block,mul_left_comm ((b:ℂ)^m) a,abs_sub_le_iff]
  constructor <;> linarith only [hu x hx,hv x hx]

end Directions.Critical.ComplexGap.Mixed
