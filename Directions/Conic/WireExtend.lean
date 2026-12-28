module

public import Directions.Conic.WireSeed

/-!
# A prefix of rich directions followed by all directions to exceptional pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

structure Grown (A P : Finset ℂ) (h k : ℕ) : Prop where
  sub : A⊆P
  reg : Regular P
  symm : SymmetricAtZero P
  nz : 0∉P
  beyond : ∀ x∈P, x∉A → 1 < |x.im|
  before : Prefix A P
  size : P.card=h+2*k
  dirs : (lines P).card=(k+1)*h+k^2

theorem Seed.grow (hA : Seed A F h) (k : ℕ) : ∃ P, Grown A P h k := by
  obtain ⟨a,ha⟩ := (slopeSet A).exists_le
  induction k with
  | zero =>
    refine ⟨A,Subset.refl _,hA.reg,hA.symm,hA.nz,fun _ hx h => (h hx).elim,
      fun _ hx h => (h hx).elim,by simp [hA.size],by simp [hA.dirs]⟩
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨p,hp,hf⟩ := beyond_fresh P a
    obtain ⟨hp',h₁,h₂⟩ := pair_notMem hP.symm hf
    refine ⟨insert (-p) (insert p P),hP.sub.trans ((subset_insert ..).trans (subset_insert ..)),
      ⟨general_pair hP.reg.gen hP.symm hP.nz hf,sep_add hP.symm hP.reg.sep hp⟩,
      ?_,?_,?_,hP.before.add hP.symm ha hp hf,?_,?_⟩
    · intro x hx
      simp only [mem_insert] at hx ⊢
      rcases hx with rfl|rfl|hx
      · simp
      · exact Or.inl rfl
      exact Or.inr (Or.inr (hP.symm _ hx))
    · simp [hP.nz,hp'.symm,Ne.symm (neg_ne_zero.mpr hp')]
    · intro x hx hne
      simp only [mem_insert] at hx
      have hh := hp.1.trans_le (le_abs_self _)
      rcases hx with rfl|rfl|hx
      · rwa [neg_im,abs_neg]
      · exact hh
      exact hP.beyond _ hx hne
    · rw [card_insert_of_notMem h₂,card_insert_of_notMem h₁,hP.size]
      omega
    rw [LinearBound.pair_count hP.symm hP.nz hf,hP.size,hP.dirs]
    ring

end Local

end Wiring

end Directions
