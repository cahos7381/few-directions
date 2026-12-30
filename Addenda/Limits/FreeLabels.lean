module

public import Addenda.Limits.FreeTile

/-!
# Homogeneous integer coordinates for the eight reference factors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

def dot (Y : Finset ℂ) (τ : ℂ → ℂ) (e : ℂ → ℤ) := ∏ y ∈ Y, (τ y) ^ (e y)
def degree (Y : Finset ℂ) (e : ℂ → ℤ) := ∑ y ∈ Y, e y
def face (b : Bool) (i j : ℂ) : ℤ := if b then (if j=i then 0 else 1) else (if j=i then 1 else 0)
def height (Y : Finset ℂ) (b : Bool) : ℤ := if b then 0 else (Y.card:ℤ)-2

theorem dot_add (ht : ∀ y ∈ Y, τ y ≠ 0) (e f : ℂ → ℤ) :
    dot Y τ (e+f) = dot Y τ e * dot Y τ f := by
  simp only [dot,←prod_mul_distrib,Pi.add_apply]
  exact prod_congr rfl fun y hy => zpow_add₀ (ht y hy) _ _

theorem dot_sub (ht : ∀ y ∈ Y, τ y ≠ 0) (e f : ℂ → ℤ) :
    dot Y τ (e-f) = dot Y τ e / dot Y τ f := by
  simp only [dot,←prod_div_distrib,Pi.sub_apply]
  exact prod_congr rfl fun y hy => zpow_sub₀ (ht y hy) _ _

theorem dot_ne (ht : ∀ y ∈ Y, τ y ≠ 0) (e : ℂ → ℤ) : dot Y τ e ≠ 0 :=
  prod_ne_zero_iff.mpr fun y hy => zpow_ne_zero _ (ht y hy)

theorem face_bound (b : Bool) (i j : ℂ) : 0 ≤ face b i j ∧ face b i j ≤ 1 := by
  unfold face
  split_ifs <;> decide

theorem face_degree (hx : x ∈ Y) (b : Bool) :
    degree Y (face b x) + height Y b = (Y.card:ℤ)-1 := by
  have ha : ∀ y ∈ Y.erase x, y ≠ x := fun _ h => (mem_erase.mp h).1
  rw [degree,←add_sum_erase _ _ hx]
  cases b
  · simp [face,height];omega
  have he : ∑ y ∈ Y.erase x, face true x y = ((Y.erase x).card:ℤ) := by
    rw [sum_congr rfl (show ∀ y ∈ Y.erase x, face true x y = 1 by
      intro y h; simp [face,ha _ h]),sum_const];simp
  rw [he,card_erase_of_mem hx]
  have := card_pos.mpr (show Y.Nonempty from ⟨x,hx⟩)
  simp [height,face]
  omega

theorem face_dot (hy : x ∈ Y) (τ : ℂ → ℂ) (b : Bool) :
    dot Y τ (face b x) = if b then ∏ y ∈ Y.erase x, τ y else τ x := by
  rw [dot,←mul_prod_erase _ _ hy]
  have he : ∀ y ∈ Y.erase x, y ≠ x := fun _ h => (mem_erase.mp h).1
  cases b <;> simp [face]
  apply prod_congr rfl
  intro y h
  simp [he _ h]

theorem factor_dot (hn : x ≠ 0) (hy : x ∈ Y) (b : Bool) :
    dot Y id (face b x) = factor (productOf Y) (x,b) := by
  rw [face_dot hy,productOf,←mul_prod_erase _ _ hy]
  cases b <;> simp [factor,hn]

end Generic

end Trace

end Directions
