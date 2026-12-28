module

public import Directions.Conic.SpinForward

/-!
# Every gap occurs when both columns together miss only two endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}
variable {σ : ℂ → ℕ}

def consecutive (R : Finset ℕ) := R.filter fun j => j+1∈R

def gaps (P : Finset ℂ) (i : ℕ) (σ : ℂ → ℕ) :=
  (forward P i σ).image fun e => σ e.1

theorem mem_gaps :
    j∈gaps P i σ ↔ ∃ x y, (x,y)∈chain P i ∧ σ x=j ∧ σ y=j+1 := by
  simp only [gaps,forward,mem_image,mem_filter,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨h,he⟩,rfl⟩
    exact ⟨x,y,h,rfl,he.symm⟩
  rintro ⟨x,y,h,rfl,he⟩
  exact ⟨x,y,⟨h,he.symm⟩,rfl⟩

theorem gaps_sub (hP : Regular P) (i : ℕ) (σ : ℂ → ℕ) :
    gaps P i σ⊆consecutive (P.image σ) := by
  intro j hj
  obtain ⟨x,y,h,rfl,hy⟩ := mem_gaps.mp hj
  obtain ⟨hx,hv⟩ := chain_vertices hP h
  exact mem_filter.mpr ⟨mem_image_of_mem _ hx,mem_image.mpr ⟨_,hv,hy⟩⟩

theorem gaps_count (hP : Regular P) (hi : Set.InjOn σ ↑P) :
    (gaps P i σ).card=(forward P i σ).card := by
  apply card_image_of_injOn
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu (he : σ x=σ u)
  obtain ⟨hx,hxy⟩ := mem_filter.mp hx
  obtain ⟨hu,huv⟩ := mem_filter.mp hu
  obtain ⟨hx,hy⟩ := chain_vertices hP hx
  obtain ⟨hu,hv⟩ := chain_vertices hP hu
  exact Prod.ext (hi hx hu he) (hi hy hv (hxy.symm.trans ((congrArg Nat.succ he).trans huv)))

theorem consecutive_range (n : ℕ) : consecutive (range n)=range (n-1) := by
  ext i
  simp only [consecutive,mem_filter,mem_range]
  omega

theorem gap_all (hP : Regular P) (hv : vacancies P i=2) :
    gaps P i (slot P i)=consecutive (P.image (slot P i)) := by
  apply eq_of_subset_of_card_le (gaps_sub hP _ _)
  rw [gaps_count hP (slot_inj hP i),slot_range hP,consecutive_range,card_range]
  have := forward_tally hP (ruler hP i)
  omega

end Turn

end Directions
