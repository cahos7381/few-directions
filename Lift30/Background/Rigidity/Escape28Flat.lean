module

public import Lift30.Background.Rigidity.Escape28NoClock

/-!
# Sparse boxes at a sequence of widths imply dispersed velocities

For each fixed accuracy one height and one positive width suffice.
No relation between these choices for different accuracies is needed.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology

namespace Directions.BandGap.Escape28.Clock

variable {x y : ℕ → ℝ} {k t C N : ℕ} {d : ℝ} {T : ℕ → ℕ} {δ : ℕ → ℝ}

/-- A finite family of diameter strictly below the indicated box dimensions
contains at most `t/k` observations. Indices, not distinct values, are counted. -/
def Narrow (x y : ℕ → ℝ) (k t : ℕ) (d : ℝ) (A : Finset ℕ) : Prop :=
  (∀ i ∈ A, ∀ j ∈ A, |x i-x j| < d ∧ |y i-y j| < (t:ℝ)) → k*A.card ≤ t

theorem band_count (ht : 0 < t) (hn : t ≤ N)
    (hy : ∀ i, |y i| ≤ (C:ℝ)*(i+1:ℝ)) (hs : ∀ A, Narrow x y k t d A) (u : ℝ) :
    k*((range N).filter fun i => |x i-u| < d/2).card ≤ (2*C+1)*N := by
  let A := (range N).filter fun i => |x i-u| < d/2
  let b (i : ℕ) := ⌊(y i+C*(N:ℝ))/t⌋₊
  let M := 2*C*N/t+1
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hg (i) (hi : i ∈ A) :
      (b i:ℝ)*t ≤ y i+C*(N:ℝ) ∧ y i+C*(N:ℝ) < ((b i:ℝ)+1)*t ∧ b i < M := by
    have hv : (i:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp hi).1)
    obtain ⟨hl,hu⟩ := abs_le.mp ((hy i).trans
      (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg C)))
    have hb : (b i:ℝ)*t ≤ y i+C*(N:ℝ) := (le_div_iff₀ ht').mp
      (Nat.floor_le (div_nonneg (by linarith only [hl]) ht'.le))
    refine ⟨hb,(div_lt_iff₀ ht').mp (Nat.lt_floor_add_one _),?_⟩
    apply Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr _)
    have : (b i:ℝ)*t ≤ 2*C*(N:ℝ) := by linarith only [hb,hu]
    exact_mod_cast this
  have hm : Set.MapsTo b ↑A ↑(range M) := fun i hi => mem_range.mpr (hg i hi).2.2
  have hc (j) (_ : j ∈ range M) : k*(A.filter fun i => b i = j).card ≤ t := by
    apply hs
    intro i hi a ha
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    have h₁ := hg i hi
    have h₂ := hg a ha
    rw [he] at h₁
    rw [hf] at h₂
    constructor
    · obtain ⟨p,q⟩ := abs_lt.mp (mem_filter.mp hi).2
      obtain ⟨r,s⟩ := abs_lt.mp (mem_filter.mp ha).2
      exact abs_lt.mpr ⟨by linarith only [p,s],by linarith only [q,r]⟩
    exact abs_lt.mpr ⟨by linarith only [h₁.1,h₂.2.1],by linarith only [h₁.2.1,h₂.1]⟩
  change k*A.card ≤ _
  rw [card_eq_sum_card_fiberwise hm,mul_sum]
  apply (sum_le_sum hc).trans
  rw [sum_const,smul_eq_mul,card_range]
  dsimp [M]
  linarith only [Nat.div_mul_le_self (2*C*N) t,hn]

theorem spread_of_boxes (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < δ i)
    (hy : ∀ i, |y i| ≤ (C:ℝ)*(i+1:ℝ))
    (hs : ∀ k A, Narrow x y k (T k) (δ k) A) : Dispersed x := by
  intro S
  let k := 4*S.card*(2*C+1)+1
  refine ⟨δ k/2,by have := hd k; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (T k)] with N hN
  let A (u : ℝ) := (range N).filter fun i => |x i-u| < δ k/2
  let Z := S.biUnion A
  have hz : Z ⊆ range N := biUnion_subset.mpr fun _ _ => filter_subset ..
  have hc : k*Z.card ≤ S.card*((2*C+1)*N) := by
    apply (Nat.mul_le_mul_left k (card_biUnion_le (s := S) (t := A))).trans
    rw [mul_sum]
    apply (sum_le_sum fun u (_ : u ∈ S) => band_count (ht k) hN hy (hs k) u).trans
    simp
  have hv : 4*Z.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := k) _ (Nat.succ_pos _)
    dsimp [k] at hc ⊢
    linarith only [hc,Nat.zero_le N]
  refine ⟨range N \ Z,sdiff_subset,?_,fun i hi u hu => ?_⟩
  · have := card_sdiff_add_card_eq_card hz
    rw [card_range] at this
    omega
  by_contra! hlt
  exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hlt⟩⟩)

end Directions.BandGap.Escape28.Clock
