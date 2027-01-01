/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedConcrete

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

def best (S : Finset Chart) (W : Finset ℂ) (k : ℕ) :=
  sInf {n : ℕ | ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (joint S A).card=n}

theorem best_attained (S : Finset Chart) (hW : W.card≤k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (joint S A).card=best S W k := by
  obtain ⟨A,hw,hk⟩ := Infinite.exists_superset_card_eq W k hW
  exact Nat.sInf_mem (s := {n : ℕ | ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (joint S A).card=n})
    ⟨_,A,hw,hk,rfl⟩

theorem best_le (S : Finset Chart) (hW : W⊆A) (hA : A.card=k) :
    best S W k ≤ (joint S A).card :=
  Nat.sInf_le (s := {n : ℕ | ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (joint S A).card=n})
    ⟨A,hW,hA,rfl⟩

def score (d k n : ℕ) : ℝ := ((n:ℝ)/k)^d*log k

theorem score_mono (d k : ℕ) : Monotone (score d k) := by
  intro i j h
  unfold score
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  gcongr

theorem best_limit {F : ℕ → Finset Chart} {V : ℕ → Finset ℂ}
    (hV : ∀ᶠ k in atTop, (V k).card≤k)
    (hl : ∀ x < a, ∀ᶠ k in atTop, ∀ A : Finset ℂ, A.card=k →
        x < score d k (joint (F k) A).card)
    (hu : ∀ y > a, ∀ᶠ k in atTop, ∃ A : Finset ℂ, V k⊆A ∧ A.card=k ∧
        score d k (joint (F k) A).card < y) :
    Tendsto (fun k => score d k (best (F k) (V k) k)) atTop (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [hV,hl x hx] with k hk hh
    obtain ⟨A,_,hA,he⟩ := best_attained (F k) hk
    rw [←he]
    exact hh A hA
  intro y hy
  filter_upwards [hu y hy] with k hk
  obtain ⟨A,hw,hA,he⟩ := hk
  exact lt_of_le_of_lt (score_mono d k (best_le _ hw hA)) he


end Mixed

end ComplexGap

end Directions.Critical
