/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The last layer of a finite tower of complex dilates. -/

namespace ComplexGap

namespace Tower

variable {q x : ℂ} {Y : Finset ℂ} {n : ℕ}

/-- The first $n$ inverse dilates of the seed. -/
def layers (q : ℂ) (Y : Finset ℂ) (n : ℕ) : Finset ℂ :=
  (range n).biUnion fun j => Y.image fun y => y / q^j

theorem mem_layers : x ∈ layers q Y n ↔ ∃ j<n, ∃ y∈Y, y/q^j = x := by
  simp only [layers, mem_biUnion, mem_range, mem_image]

theorem seed_subset (q : ℂ) (Y : Finset ℂ) (hn : 0 < n) : Y ⊆ layers q Y n := by
  intro x hx
  exact mem_layers.mpr ⟨0,hn,x,hx,by simp⟩

theorem layers_subset (q : ℂ) (Y : Finset ℂ) (n : ℕ) :
    layers q Y n ⊆ layers q Y (n+1) := by
  intro x hx
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_layers.mp hx
  exact mem_layers.mpr ⟨j,by omega,y,hy,rfl⟩

theorem layers_card (q : ℂ) (Y : Finset ℂ) (n : ℕ) :
    (layers q Y n).card ≤ n * Y.card := by
  calc
    _ ≤ ∑ j∈range n, (Y.image fun y => y/q^j).card := card_biUnion_le
    _ ≤ ∑ _j∈range n, Y.card := Finset.sum_le_sum fun _ _ => card_image_le
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem layers_succ (q : ℂ) (Y : Finset ℂ) (n : ℕ) :
    layers q Y (n+1) = Y ∪ (layers q Y n).image (· / q) := by
  ext x
  rw [mem_union,mem_image]
  constructor
  · intro hx
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_layers.mp hx
    cases j with
    | zero => left; simpa using hy
    | succ j =>
      exact Or.inr ⟨_,mem_layers.mpr ⟨j,by omega,y,hy,rfl⟩,by rw [pow_succ,div_mul_eq_div_div]⟩
  rintro (hx|⟨z,hz,rfl⟩)
  · exact seed_subset q Y (by omega) hx
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_layers.mp hz
  exact mem_layers.mpr ⟨j+1,by omega,y,hy,by rw [pow_succ,div_mul_eq_div_div]⟩

/-- Only the sites just added can give new sites at the next step. -/
theorem forward_card (q : ℂ) (Y : Finset ℂ) (n : ℕ) :
    n * (((layers q Y n).image (· / q)) \ layers q Y n).card ≤
      (layers q Y n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := layers q Y n
    let B := layers q Y (n+1)
    let f : ℂ → ℂ := (· / q)
    have hstep : B = Y ∪ A.image f := layers_succ q Y n
    have hu : B.image f \ B ⊆ (B \ A).image f := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h₁
      refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hy,fun h => h₂ ?_⟩,rfl⟩
      rw [hstep]
      exact mem_union_right _ (mem_image_of_mem _ h)
    have hv : (B.image f \ B).card ≤ (B \ A).card :=
      (card_le_card hu).trans card_image_le
    have hw : n * (B \ A).card ≤ A.card := by
      by_cases hn : 0 < n
      · have hs : B \ A ⊆ A.image f \ A := by
          intro x hx
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
          rw [hstep,mem_union] at h₁
          exact mem_sdiff.mpr ⟨h₁.resolve_left (fun h => h₂ (seed_subset q Y hn h)),h₂⟩
        exact (Nat.mul_le_mul_left n (card_le_card hs)).trans ih
      simp [Nat.eq_zero_of_not_pos hn]
    calc
      _ ≤ (n+1) * (B \ A).card := Nat.mul_le_mul_left _ hv
      _ = (B \ A).card + n * (B \ A).card := by rw [Nat.succ_mul,add_comm]
      _ ≤ (B \ A).card + A.card := Nat.add_le_add_left hw _
      _ = _ := card_sdiff_add_card_eq_card (layers_subset q Y n)

theorem dilate_card (hq : q ≠ 0) (Y : Finset ℂ) (n : ℕ) :
    n * (((layers q Y n).image (q * ·)) \ layers q Y n).card ≤
      (layers q Y n).card := by
  let A := layers q Y n
  have hinj : Function.Injective (fun x : ℂ => q * x) := fun _ _ h => mul_left_cancel₀ hq h
  have he : (A.image (· / q)).image (q * ·) = A := by
    rw [image_image]
    simp [Function.comp_def,mul_div_cancel₀ _ hq]
  have hc : (A.image (q * ·) \ A).card = (A.image (· / q) \ A).card := by
    rw [card_sdiff_comm (card_image_of_injective _ hinj),
      ←card_image_of_injective (A.image (· / q) \ A) hinj,image_sdiff _ _ hinj,he]
  change n * (A.image (q * ·) \ A).card ≤ A.card
  rw [hc]
  exact forward_card q Y n

end Tower

end ComplexGap

end Directions.Critical
