/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! At the sharp rate each quadratic coordinate normalizes to
an integer translate of the generalized pentagonal height function. -/

variable {ι : Type*} {S : Finset ι} {M N : ℕ}
  {X Y : ι → ℤ} {A B D : ℤ}

def flip (N : ℕ) (b : Bool) (y : ℤ) : ℤ := if b then (N:ℤ)-y else y

theorem flip_twice (N : ℕ) (b : Bool) (y : ℤ) : flip N b (flip N b y) = y := by
  cases b <;> simp [flip]

theorem flip_inj (N : ℕ) (b : Bool) : Function.Injective (flip N b) := by
  intro x y h
  rw [← flip_twice N b x,h,flip_twice]

theorem flip_bounds {y : ℤ} (hy : 0 ≤ y ∧ y ≤ (N:ℤ)) (b : Bool) :
    0 ≤ flip N b y ∧ flip N b y ≤ (N:ℤ) := by
  cases b <;> simp only [flip] <;> split <;> omega

def height (s : ℤ) : ℤ := s*(s-1)

theorem six_height {s : ℤ} (hs : (3:ℤ) ∣ s ∨ (3:ℤ) ∣ s-1) : (6:ℤ) ∣ height s := by
  have h₂ : (2:ℤ) ∣ height s := by
    obtain ⟨v,hv⟩ := Int.even_mul_pred_self s
    exact ⟨v,by unfold height;omega⟩
  have h₃ : (3:ℤ) ∣ height s := Int.prime_three.dvd_mul.mpr hs
  omega

theorem six_shift {s B : ℤ} (h₂ : ¬ (2:ℤ) ∣ s) (h₃ : ¬ (3:ℤ) ∣ s)
    (h : (6:ℤ) ∣ s*(s+B)) :
    ∃ a d : ℤ, B = 2*a-1 ∧ height a = 6*d := by
  have h₁ : (2:ℤ) ∣ s+B := (Int.prime_two.dvd_or_dvd
    (show (2:ℤ) ∣ s*(s+B) by omega)).resolve_left h₂
  have h₄ : (3:ℤ) ∣ s+B := (Int.prime_three.dvd_or_dvd
    (show (3:ℤ) ∣ s*(s+B) by omega)).resolve_left h₃
  let a := (B+1)/2
  have ha : B = 2*a-1 := by dsimp [a];omega
  have hb : ¬ (3:ℤ) ∣ B := fun hb => h₃ ((dvd_add_left hb).mp h₄)
  have hk : (3:ℤ) ∣ a ∨ (3:ℤ) ∣ a-1 := by
    have hp : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
    rcases hp with hp|hp|hp
    · left;omega
    · right;omega
    · exact (hb ⟨2*(a/3)+1,by omega⟩).elim
  obtain ⟨d,hd⟩ := six_height hk
  exact ⟨a,d,ha,hd⟩

/-- A positive-leading-coefficient window at modulus six. -/
theorem Window.normal (w : Window S X Y 6 N 1 B D) (c : Chart S X 6 N)
    (hu : 4 ≤ (used S X 6).card) :
    ∃ a d : ℤ, ∀ i ∈ S, 6*(Y i-d) = height (X i+a) := by
  obtain ⟨i,hi,hi'⟩ := c.zero
  obtain ⟨j,hj,h₂,h₃⟩ := empty_code hu
  have hi'' : (6:ℤ)*Y i = D := by simpa [hi'] using w.curve i hi
  have hj' : (6:ℤ) ∣ X j*(X j+B) := by
    refine ⟨Y j-Y i,?_⟩
    have hw := w.curve j hj
    norm_num at hw
    linear_combination hi'' - hw
  obtain ⟨a,d,ha,hd⟩ := six_shift h₂ h₃ hj'
  refine ⟨a,Y i-d,?_⟩
  intro k hk
  have hw := w.curve k hk
  norm_num at hw
  unfold height at *
  rw [ha] at hw
  linear_combination hw - hi'' - hd

/-- Standard parameters for a quadratic coordinate, keeping the reflection. -/
structure Profile (S : Finset ι) (X Y : ι → ℤ) (N : ℕ) where
  rev : Bool
  shift : ℤ
  offset : ℤ
  bounds : ∀ i ∈ S, 0 ≤ Y i ∧ Y i ≤ (N:ℤ)
  eqn : ∀ i ∈ S, 6*(flip N rev (Y i)-offset) = height (X i+shift)

theorem Window.profile (w : Window S X Y M N A B D) (c : Chart S X M N)
    (ha : A ≠ 0) (hf : FewLabels N) (hl : Large N S.card) :
    Nonempty (Profile S X Y N) := by
  obtain ⟨rfl,hA,hu⟩ := w.rigid c ha hf hl
  norm_num [Int.natAbs_eq_iff] at hA
  rcases hA with rfl|rfl
  · obtain ⟨a,d,h⟩ := w.normal c hu
    exact ⟨⟨false,a,d,w.bounds,h⟩⟩
  have w' : Window S X (fun i => flip N true (Y i)) 6 N 1 (-B) (6*N-D) := by
    refine ⟨fun i hi => flip_bounds (w.bounds i hi) true,?_⟩
    intro i hi
    have hh := w.curve i hi
    norm_num [flip] at hh ⊢
    linear_combination -hh
  obtain ⟨a,d,h⟩ := w'.normal c hu
  exact ⟨⟨true,a,d,w.bounds,h⟩⟩

end Directions.Grid
