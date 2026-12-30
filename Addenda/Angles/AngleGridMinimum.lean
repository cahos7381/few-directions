module

public import Addenda.Angles.AngleGridIntegral

/-!
# Uniform least bound for circular comparison data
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

def meshes (a : ι) (f : ι → ℝ) : Set ℕ :=
  {N | 0<N ∧ ∃ z : ι → ℤ,normalized a (fractions N z) ∧ ordered f (fractions N z)}

def enough (n : ℕ) : Set ℕ :=
  {B | ∀ (a : Fin n) (f : Fin n → ℝ), normalized a f → Function.Injective f →
    ∃ N∈meshes a f,N≤B}

theorem hard_least (hn : 0<n) :
    IsLeast (meshes (slot hn 0) (hard n)) (demand n) := by
  constructor
  · obtain ⟨z,hz⟩ := hard_grid hn
    exact ⟨demand_pos hn,z,hz ▸ hard_normal hn,by rw [← hz];exact fun _ _ _ _ => Iff.rfl⟩
  rintro N ⟨hN,z,hg,h⟩
  exact hard_lower hg h hN

theorem upper_enough (n : ℕ) : ceilingSize n ∈ enough n := by
  intro a f hf _
  obtain ⟨N,hN,hb,hz⟩ := finite_model hf
  rw [Fintype.card_fin] at hb
  exact ⟨N,⟨hN,hz⟩,hb⟩

theorem lower_needed (hn : 0<n) (hb : k∈enough n) : demand n≤k := by
  obtain ⟨N,hN,hk⟩ := hb _ _ (hard_normal hn) (hard_injective hn)
  exact ((hard_least hn).2 hN).trans hk

theorem least_bound (hn : 0<n) : ∃ K,IsLeast (enough n) K ∧
    demand n≤K ∧ K≤ceilingSize n := by
  have h : ∃ B,B∈enough n := ⟨_,upper_enough n⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ hk => Nat.find_min' h hk⟩,
    lower_needed hn (Nat.find_spec h),Nat.find_min' h (upper_enough n)⟩

end AngleGrid

end Directions
