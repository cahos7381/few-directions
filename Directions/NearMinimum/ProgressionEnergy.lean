module

public import Directions.NearMinimum.ProgressionPrune

/-!
# Uniform decay of additive energy for planar sets in general position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Progressions

open Dilations
open scoped Classical Pointwise

variable {P X Y D U A S B : Finset ℂ} {x y z w p q u v t : ℂ}
    {n r k c m L N K M T H W R C F G : ℕ} {i j : ℂ × ℂ}

theorem extract (hn : 0<P.card) (he : P.card^3 ≤ C*additive P) :
    ∃ Y ⊆ P, P.card ≤ 8*C*Y.card ∧ (Y-Y).card ≤ 4096*(2*C)^10*Y.card := by
  obtain ⟨X,hx,ht,D,hd,hb⟩ := sample hn (popular_mass hn he) (popular_bound hn _)
  have h₀ : 0<X.card := Nat.pos_of_mul_pos_left (hn.trans_le ht)
  have hs := core_size hb
  refine ⟨core X D,(show core X D ⊆ X from filter_subset ..).trans hx,?_,?_⟩
  · linarith only [ht,Nat.mul_le_mul_left C hs]
  have h₁ : D.card ≤ 16*(2*C)^4*(2*(2*C)*X.card) :=
    hd.trans (Nat.mul_le_mul_left _ ht)
  apply Nat.le_of_mul_le_mul_right _ h₀
  apply (core_diff X D).trans
  linarith only [Nat.pow_le_pow_left h₁ 2,Nat.mul_le_mul_left (C^10*X.card) hs]

/-- This depends only on the reciprocal density, with no restriction on P
other than general position. -/
def limit (C : ℕ) := 8*C*threshold (4096*(2*C)^10)

theorem energy_decay (hp : General P) (hn : limit C < P.card) :
    C*additive P < P.card^3 := by
  by_contra! he
  obtain ⟨Y,hy,hc,hd⟩ := extract (Nat.zero_le _ |>.trans_lt hn) he
  exact hn.not_ge (hc.trans (Nat.mul_le_mul_left _ (small (hp.mono hy) hd)))

theorem distinct_vectors {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)} (hp : General P)
    (hs : Valid s P) (he : E ⊆ P ×ˢ P) (hm : P.card^2 ≤ K*E.card)
    (hn : limit (65536*K^10*C^5) < P.card) :
    C*P.card < (E.image (view s)).card := by
  have ht := energy_decay hp hn
  have h₀ := (Nat.zero_le _).trans_lt hn
  by_contra! h
  have hu := subset_expansion hp hs he
  have hv := Nat.mul_le_mul_left (65536*P.card^12*additive P) (Nat.pow_le_pow_left h 5)
  linarith only [Nat.mul_le_mul_left (K^10) (hu.trans hv),
    Nat.pow_le_pow_left hm 10,Nat.mul_lt_mul_of_pos_left ht (pow_pos h₀ 17)]

end Progressions

end Directions
