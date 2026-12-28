module

public import Directions.NearMinimum.ProgressionGraph
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# A uniform bound for a general-position set with small doubling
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

open SimpleGraph TripartiteFromTriangles

def size (P : Finset ℂ) := (P-P).card + P.card + (P+P).card

theorem size_bound (hn : 0<P.card) (hd : (P-P).card ≤ K*P.card) :
    size P ≤ (K+1+K^2)*P.card := by
  have hs : (P+P).card ≤ K^2*P.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    exact ((ruzsa_triangle_inequality_add_sub_sub P P P).trans
      (Nat.mul_le_mul hd hd)).trans_eq (by ring)
  unfold size
  linarith only [hd,hs]

theorem removal (hp : General P) {ε : ℝ} (he : ε*(size P:ℝ)^2 ≤ (P.card:ℝ)^2) :
    triangleRemovalBound ε*(size P:ℝ)^3 ≤ (P.card:ℝ)^2 := by
  have : NoAccidental (triples P) := no_extra hp
  have hh : (graph (triples P)).FarFromTriangleFree ε := by
    apply farFromTriangleFree
    simpa only [size,Fintype.card_coe,triple_size,Nat.cast_pow] using he
  have h := hh.le_card_cliqueFinset
  rw [card_triangles,triple_size] at h
  simpa only [size,Fintype.card_sum,Fintype.card_coe,add_assoc,Nat.cast_pow] using h

def threshold (K : ℕ) :=
  ⌈(triangleRemovalBound (((K+1+K^2 : ℕ) : ℝ)^2)⁻¹)⁻¹⌉₊

theorem small (hp : General P) (hd : (P-P).card ≤ K*P.card) : P.card ≤ threshold K := by
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · omega
  let B : ℝ := ((K+1+K^2:ℕ):ℝ)
  let ε := (B^2)⁻¹
  have hB : 0<B := by unfold B;positivity
  have he : 0<ε := by unfold ε;positivity
  have hδ := triangleRemovalBound_pos he
  have hb : (size P:ℝ) ≤ B*P.card := by
    unfold B
    exact_mod_cast size_bound hn hd
  have ht : ε*(size P:ℝ)^2 ≤ (P.card:ℝ)^2 := by
    rw [show ε=(B^2)⁻¹ by rfl,inv_mul_le_iff₀ (by positivity)]
    simpa only [mul_pow] using (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
  have hu : (P.card:ℝ) ≤ size P := by
    exact_mod_cast (show P.card ≤ size P by unfold size;omega)
  have hv := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3) hδ.le).trans (removal hp ht)
  have hh : (P.card:ℝ) ≤ (triangleRemovalBound ε)⁻¹ := by
    rw [←one_div,le_div_iff₀ hδ]
    apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
    linarith only [hv]
  exact_mod_cast (hh.trans (Nat.le_ceil _))

end Progressions

end Directions
