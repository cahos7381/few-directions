/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandPhase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

variable {u z η : ℂ} {a : ℤ} {b : Fin d → ℤ}

theorem Specializes.signed {w : Fin d → ℂ} (h : Specializes q u w z)
    (a : ℤ) (b : Fin d → ℤ) (hu : u ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hz : z ≠ 0) (hw : ∀ i, w i ≠ 0) :
    Specializes (fun i => (q i)^a/u^(b i)) (u^a.sign)
      (fun i => (w i)^a/z^(b i)) (z^a.sign) := by
  refine h.substitute (Pair.left.zpow hu hz a.sign) ?_
  intro i
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ((Pair.right i).zpow (hq i) (hw i) a).mul
    ((Pair.left.zpow hu hz (b i)).inv (zpow_ne_zero _ hu) (zpow_ne_zero _ hz))

/-- Local expansion suffices after a common power in all coordinates. -/
theorem ExpansionOn.expand (h : ExpansionOn q u) :
    ∃ N : ℕ, 0 < N ∧ Expansion (fun i => q i^N) (u^N) := by
  obtain ⟨ω,hω,δ,hd,h⟩ := h
  obtain ⟨N,hN,h₁,h₂⟩ := Expand.choose_power hd
  refine ⟨N,hN,fun w hw => ?_⟩
  choose x hx hu hb using fun i => Expand.root_near (w i) (ω i) N (hw i) (hω i) hN
  obtain ⟨z,hz,hs⟩ := h x hu (fun i => lt_of_le_of_lt (hb i) h₁)
  refine ⟨z^N,?_,?_⟩
  · rw [norm_pow]
    exact h₂.trans (pow_le_pow_left₀ (by positivity) hz _)
  have he : (fun i => x i^N) = w := funext hx
  exact he ▸ hs.power N

/-- Signed monomial coordinates convert a radial branch into uniform expansion. -/
theorem PowerBranch.expand (h : PowerBranch q u a b η) (ha : a ≠ 0) (hη : ‖η‖ = 1)
    (hu : u ≠ 0) (hq : ∀ i, q i ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ Expansion (fun i => ((q i)^a/u^(b i))^N) ((u^a.sign)^N) := by
  obtain ⟨ω,hω,δ,hd,h⟩ := h
  obtain ⟨N,hN,h₁,h₂⟩ := Expand.choose_power hd
  refine ⟨N,hN,fun w hw => ?_⟩
  choose x hu' hb hx using fun i =>
    Expand.phase ha (hw i) (hω i) (show ‖η^(b i)‖ = 1 by rw [norm_zpow,hη,one_zpow]) hN h₁
  obtain ⟨t,ht,hs⟩ := h x hu' hb
  have ht₀ : t ≠ 0 := by intro h; rw [h, norm_zero] at ht; linarith
  have hη₀ : η ≠ 0 := by intro h; simp [h] at hη
  have hx₀ : ∀ i, x i ≠ 0 := by
    intro i hi
    have hm := hu' i
    simp [hi] at hm
  have hp := (hs.signed a b hu hq (mul_ne_zero hη₀ (zpow_ne_zero _ ht₀))
    (fun i => mul_ne_zero (hx₀ i) (zpow_ne_zero _ ht₀))).power N
  have he : (fun i => ((x i*t^(b i))^a / (η*t^a)^(b i))^N) = w := by
    funext i
    rw [Expand.cancel _ _ _ ht₀]
    exact hx i
  rw [he] at hp
  refine ⟨((η*t^a)^a.sign)^N,?_,hp⟩
  rw [norm_pow]
  exact h₂.trans (pow_le_pow_left₀ (by positivity) (Expand.gain ha hη hd ht) _)

end ComplexGap


end Directions.Critical
