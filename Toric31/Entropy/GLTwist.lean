/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

/-- A multiplier preserving the full rational translation space. -/
def Stable (v : Fin r → ℂ) (τ : ℂ) : Prop :=
  τ ≠ 0 ∧ ∀ x : ℂ, τ*x ∈ Submodule.span ℚ (Set.range v) ↔
    x ∈ Submodule.span ℚ (Set.range v)

theorem stable_one (v : Fin r → ℂ) : Stable v 1 := by simp [Stable]

theorem Stable.mul {τ σ : ℂ} (ht : Stable v τ) (hs : Stable v σ) : Stable v (τ*σ) :=
  ⟨mul_ne_zero ht.1 hs.1, fun x => by rw [mul_assoc, ht.2, hs.2]⟩

theorem Stable.pow {τ : ℂ} (ht : Stable v τ) (n : ℕ) : Stable v (τ^n) := by
  induction n with
  | zero => simpa using stable_one v
  | succ n ih => rw [pow_succ]; exact ih.mul ht

/-- Twists can occur both on measured steps and on the auxiliary cheap
basis steps. Each twist acts invertibly on the rational translation space. -/
structure Twisted (B : Finset (Grid d)) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (A : Finset ℂ) (C L e : ℕ) where
  independent : AlgebraicIndependent ℚ q
  vectors : LinearIndependent (field q) v
  step : ∀ j, Step A (C*e) (v j)
  cheap : ∀ i, ∃ σ, Stable v σ ∧ Action A (L*e) (σ*q i)
  target : Finset ℂ
  bound : target.card ≤ A.card+e
  offset : B → ℂ
  twist : B → ℂ
  stable : ∀ b, Stable v (twist b)
  into : ∀ b : B, A.image (fun x => (twist b*mono q b.val)*x+offset b) ⊆ target

def Frame.twisted (h : Frame B q v A C L e) : Twisted B q v A C L e where
  independent := h.independent
  vectors := h.vectors
  step := h.step
  cheap := fun i => ⟨1, stable_one v, by simpa using h.cheap i⟩
  target := h.target
  bound := h.bound
  offset := h.offset
  twist := fun _ => 1
  stable := fun _ => stable_one v
  into := fun b => by simpa using h.into b

variable (h : Twisted B q v A C L e)

def Twisted.move (b : B) (x : ℂ) : ℂ := (h.twist b * mono q b.val)*x+h.offset b

theorem Twisted.move_inj (b : B) : Function.Injective (h.move b) := by
  intro x y he
  exact mul_left_cancel₀ (mul_ne_zero (h.stable b).1 (mono_ne h.independent _))
    (add_right_cancel he)

include h in
theorem Twisted.close (hm : 0<m) (n : Grid d) :
    ∃ σ, Stable v σ ∧ Action A (d*m*(L*e)) (σ*mono q (n-corner m n)) := by
  let s : Fin d → Fin (m+1) := fun i => ⟨(n i % m).toNat,by
    have := Int.emod_lt_of_pos (n i) (show 0<(m:ℤ) by positivity)
    omega⟩
  have he : mono q (n-corner m n)=Dimension.word q s := by
    refine prod_congr rfl fun i _ => ?_
    rw [←zpow_natCast]
    congr 1
    simp only [Pi.sub_apply,corner,outer,part,←Int.emod_def,s]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).symm
  choose σ hσ hact using h.cheap
  refine ⟨Dimension.word σ s, ?_, ?_⟩
  · exact prod_induction _ (Stable v) (fun _ _ => Stable.mul)
      (stable_one v) (fun i _ => (hσ i).pow _)
  · rw [he]
    simpa only [Dimension.word, mul_pow, prod_mul_distrib] using Dimension.word_action hact s

end Label.General

end ComplexGap


end Directions.Critical
