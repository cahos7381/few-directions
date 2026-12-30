module

public import Addenda.Angles.AngleGridTransfer

/-!
# Normalized angles and their labelled circular order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

variable {f g : ι → ℝ} {a : ι}

def normalized (a : ι) (f : ι → ℝ) : Prop := f a=0 ∧ ∀ i, f i∈Set.Ico (0:ℝ) 1

def sums (f : ι → ℝ) (i j : ι) : ℝ := Int.fract (f i+f j)

def ordered (f g : ι → ℝ) : Prop :=
  ∀ i j k l, sums f i j ≤ sums f k l ↔ sums g i j ≤ sums g k l

theorem comparisons.lt (h : comparisons f g) (i j k l : ι) (t : ℤ) (ht : |t|≤2) :
    f i+f j<f k+f l+t ↔ g i+g j<g k+g l+t := by
  have hs := h k l i j (-t) (by rwa [abs_neg])
  rw [Int.cast_neg] at hs
  constructor
  · intro h1;by_contra! h2;have := hs.mpr (by linarith);linarith
  intro h1;by_contra! h2;have := hs.mp (by linarith);linarith

theorem comparisons.order (h : comparisons f g) (i j : ι) : f i≤f j ↔ g i≤g j := by
  simpa only [Int.cast_zero,add_zero,add_le_add_iff_right] using h i i j i 0 (by norm_num)

theorem comparisons.normal (h : comparisons f g) (hf : normalized a f) (hg : g a=0) :
    normalized a g := by
  refine ⟨hg, fun i => ?_⟩
  have h1 := h.order a i
  have h2 := h.lt i a a a 1 (by norm_num)
  rw [hf.1,hg] at h1 h2
  obtain ⟨h3,h4⟩ := hf.2 i
  simp only [Int.cast_one,zero_add,add_zero] at h2
  exact ⟨h1.mp h3,h2.mp h4⟩

theorem normalized.bounds (hf : normalized a f) (i j : ι) :
    0≤f i+f j ∧ f i+f j<2 := by
  obtain ⟨hi,hi'⟩ := hf.2 i
  obtain ⟨hj,hj'⟩ := hf.2 j
  exact ⟨by linarith,by linarith⟩

theorem normalized.carry (hf : normalized a f) (i j : ι) :
    ⌊f i+f j⌋ = if f i+f j<1 then 0 else 1 := by
  obtain ⟨hn,hb⟩ := hf.bounds i j
  split <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith

theorem comparisons.floor (h : comparisons f g) (hf : normalized a f)
    (hg : normalized a g) (i j : ι) : ⌊f i+f j⌋=⌊g i+g j⌋ := by
  have h1 := h.lt i j a a 1 (by norm_num)
  simp only [hf.1,hg.1,zero_add,Int.cast_one] at h1
  simp only [hf.carry i j,hg.carry i j,h1]

theorem comparisons.ordered (h : comparisons f g) (hf : normalized a f)
    (hg : normalized a g) : ordered f g := by
  intro i j k l
  have hb : |⌊f i+f j⌋-⌊f k+f l⌋|≤2 := by
    rw [hf.carry i j,hf.carry k l,abs_le];split_ifs <;> omega
  have h1 := h i j k l _ hb
  rw [Int.cast_sub] at h1
  simp only [sums,Int.fract,←h.floor hf hg i j,←h.floor hf hg k l]
  constructor
  · intro h2;have := h1.mp (by linarith);linarith
  intro h2;have := h1.mpr (by linarith);linarith

end AngleGrid

end Directions
