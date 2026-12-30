/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleFans

/-!
# Packing cells at a prescribed projected spacing
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {ι : Type*} {E : Finset ι} {f : ι → ℝ} {δ r b₀ : ℝ}

def aisle (E : Finset ι) (f : ι → ℝ) (b r : ℝ) :=
  E.filter fun e => |f e-b| ≤ r

theorem pack_cell (hs : ∀ e ∈ E, (aisle E f (f e) δ).card ≤ M) (k : ℕ) (b : ℝ) :
    (E.filter fun e => k*δ+b ≤ f e ∧ f e < (k+1:ℝ)*δ+b).card ≤ M := by
  let U := E.filter fun e => k*δ+b ≤ f e ∧ f e < (k+1:ℝ)*δ+b
  rcases U.eq_empty_or_nonempty with hu|⟨u,hu⟩
  · change U.card ≤ M
    simp [hu]
  obtain ⟨hu,h₁,h₂⟩ := mem_filter.mp hu
  apply le_trans _ (hs _ hu)
  apply card_le_card
  intro x hx
  obtain ⟨hx,h₃,h₄⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem pack_size (hδ : 0 < δ) (hr : δ ≤ r)
    (hs : ∀ e ∈ E, (aisle E f (f e) δ).card ≤ M) (b : ℝ) :
    ((aisle E f b (2*r)).card : ℝ)*δ ≤ 5*r*M := by
  let c := b-2*r
  let n := ⌊4*r/δ⌋₊
  let U := fun k : ℕ => E.filter fun e => k*δ+c ≤ f e ∧ f e < (k+1:ℝ)*δ+c
  have hu : aisle E f b (2*r) ⊆ (range (n+1)).biUnion U := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    let k := ⌊(f x-c)/δ⌋₊
    have h₃ : k ≤ n := Nat.floor_mono
      (div_le_div_of_nonneg_right (by unfold c;linarith) hδ.le)
    have h₄ : (k:ℝ)*δ ≤ f x-c := (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (by unfold c;linarith) hδ.le))
    have h₅ : f x-c < (k+1:ℝ)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,by linarith,by linarith⟩⟩
  have hU : ∀ k ∈ range (n+1), (U k).card ≤ M := fun k _ => pack_cell hs k c
  have h := (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum hU))
  rw [sum_const,smul_eq_mul,card_range] at h
  have h' : ((aisle E f b (2*r)).card:ℝ) ≤ ((n:ℝ)+1)*M := by exact_mod_cast h
  have hn : (n:ℝ)*δ ≤ 4*r := (le_div_iff₀ hδ).mp
    (Nat.floor_le (div_nonneg (by linarith) hδ.le))
  calc
    _ ≤ ((n:ℝ)+1)*M*δ := mul_le_mul_of_nonneg_right h' hδ.le
    _ = (n*δ+δ)*(M:ℝ) := by ring
    _ ≤ 5*r*M := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end Directions.BandGap.Lift.Angles
