module

public import Directions.Reduction.ChargeCross

/-!
# Two fans pay for every point on a pair of rays
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

variable {t : ℝ}

theorem abs_strict {p q r s : ℝ} (hr : r ≠ 0) (h₁ : |p| ≤ |r|) (h₂ : |q| < |s|) :
    p*q ≠ r*s := by
  intro h
  have he := congrArg abs h
  rw [abs_mul,abs_mul] at he
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_lt_mul_of_pos_left h₂ (abs_pos.mpr hr))).ne he

theorem separates.fan_budget (hs : separates V t) (ho : o∈V) (hm : capacity V w M)
    (hne : d≠e) (ha : A ⊆ arm V o d) (hb : B ⊆ arm V o e)
    (ha' : A.Nonempty) (hb' : B.Nonempty)
    (hi : Set.InjOn (fun y => |loc t o y|) (B : Set ℂ))
    (hd : ∀ x∈A, ∀ y∈B, code (x-y) ∈ D) :
    (∑ x∈A, w x) + (∑ y∈B, w y) ≤ ∑ k∈D, M k := by
  obtain ⟨a,ha₀,h₁⟩ := exists_max_image A (fun x => |loc t o x|) ha'
  obtain ⟨b,hb₀,h₂⟩ := exists_max_image B (fun y => |loc t o y|) hb'
  let f := fun x => code (x-b)
  let g := fun y => code (a-y)
  have hf : Set.InjOn f (A : Set ℂ) := by
    intro x hx z hz he
    have h := hs.proportional ho hne (ha hx) (hb hb₀) (ha hz) (hb hb₀) he
    exact hs.inj o (mem_arm.mp (ha hx)).1 (mem_arm.mp (ha hz)).1
      (mul_right_cancel₀ (hs.loc_ne ho (hb hb₀)) h)
  have hg : Set.InjOn g (↑(B.erase b) : Set ℂ) := by
    intro y hy z hz he
    have hy' := hb (mem_erase.mp hy).2
    have hz' := hb (mem_erase.mp hz).2
    have h := hs.proportional ho hne (ha ha₀) hy' (ha ha₀) hz' he
    exact hs.inj o (mem_arm.mp hy').1 (mem_arm.mp hz').1
      (mul_left_cancel₀ (hs.loc_ne ho (ha ha₀)) h.symm)
  have hdis : Disjoint (A.image f) ((B.erase b).image g) := by
    refine disjoint_left.mpr (fun k hk hk' => ?_)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨y,hy,he⟩ := mem_image.mp hk'
    obtain ⟨hyb,hy⟩ := mem_erase.mp hy
    have hlt : |loc t o y| < |loc t o b| :=
      lt_of_le_of_ne (h₂ _ hy) (fun h => hyb (hi hy hb₀ h))
    exact abs_strict (hs.loc_ne ho (ha ha₀)) (h₁ _ hx) hlt
      (hs.proportional ho hne (ha hx) (hb hb₀) (ha ha₀) (hb hy) he.symm)
  have hsub : A.image f ∪ (B.erase b).image g ⊆ D := by
    refine union_subset (image_subset_iff.mpr (fun x hx => hd x hx b hb₀)) ?_
    exact image_subset_iff.mpr (fun y hy => hd a ha₀ y (mem_erase.mp hy).2)
  have hpair (x : ℂ) (hx : x∈A) (y : ℂ) (hy : y∈B) : w x + w y ≤ M (code (x-y)) :=
    pair_capacity hm (mem_arm.mp (ha hx)).1 (mem_arm.mp (hb hy)).1
      (apart hne (ha hx) (hb hy))
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [sum_union hdis,sum_image hf,sum_image hg]
  have hA : (∑ x∈A, (w x+w b)) ≤ ∑ x∈A, M (f x) :=
    sum_le_sum (fun x hx => hpair x hx b hb₀)
  have hB : (∑ y∈B.erase b, w y) ≤ ∑ y∈B.erase b, M (g y) :=
    sum_le_sum (fun y hy => (Nat.le_add_left _ _).trans (hpair a ha₀ y (mem_erase.mp hy).2))
  have hcost : w b ≤ ∑ _x∈A, w b := by
    simpa using sum_le_sum_of_subset (f:=fun _ => w b) (singleton_subset_iff.mpr ha₀)
  rw [sum_add_distrib] at hA
  have hh := sum_erase_add B w hb₀
  omega

end Charge
end Directions
