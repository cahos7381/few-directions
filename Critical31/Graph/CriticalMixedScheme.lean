/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedChoices

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A certified finite list of candidate points for each extension. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

inductive Scheme where
  | radial
  | pair
  | triple (i a k c : ℕ)

def usable (m : List ℕ) (f : ℕ → ℕ → V) (j b : ℕ) : Scheme → Bool
  | .radial => decide (0 < b)
  | .pair => decide (b=0 ∧ 1 < n m (j-2))
  | .triple i a k c =>
    decide (b=0 ∧ i+1 < j ∧ a < n m i ∧ k+1 < j ∧ c < n m k) &&
    area (f (j-2) 0) (f i a) (f k c) != 0

def raw (m : List ℕ) (f : ℕ → ℕ → V) (j b : ℕ) : Scheme → List V
  | .radial => radialHits m f j b
  | .pair => intersections m f j (j-2) 1
  | .triple i a k c => intersections m f j i a ++ intersections m f j k c

def viable (f : ℕ → ℕ → V) (j b : ℕ) (p : V) :=
  if b=0 then p.above && (f (j-1) 0).ordered p else (p-f j (b-1)).above

def candidates (m : List ℕ) (f : ℕ → ℕ → V) (j b : ℕ) (s : Scheme) : List V :=
  (raw m f j b s).filter (viable f j b)

variable (H : MixedFacts m w full) (F : Apart m w f j b)
include H F

theorem raw_complete (hl : 2 ≤ j) (hj : j < m.length) (hb : b < n m j)
    {s : Scheme} (hs : usable m f j b s = true) : ∃ p ∈ raw m f j b s, p.At (w j b) := by
  have hp := H.pos (j-2) (by omega)
  have hx := H.order _ _ _ _ (by omega) hj hp (H.pos j hj)
  cases s with
  | radial =>
    rw [usable,decide_eq_true_eq] at hs
    exact radial_complete H F hl hj hb hs
  | pair =>
    rw [usable,decide_eq_true_eq] at hs
    obtain ⟨h₀,h₁⟩ := hs
    apply intersection_complete H F hl hj h₀ (by omega) h₁
    apply same_spoke_independent hx (H.along _ _ _ (by omega) hp h₁)
    intro hh
    by_cases hj' : j-2=0
    · rw [hj'] at hh h₁
      exact (H.radii 0 1 (by decide) h₁).ne (congrArg Complex.re hh)
    exact (H.radial _ 0 1 (by omega) (by omega) (by decide) h₁).ne (congrArg Complex.im hh)
  | triple i a k c =>
    rw [usable,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hs
    obtain ⟨⟨h₀,hi,ha,hk,hc⟩,hn⟩ := hs
    have ht : Directions.turn (w (j-2) 0) (w i a) (w k c) ≠ 0 := by
      intro he
      have h₁ := F _ _ (by omega) hp (by omega)
      exact hn (((F _ _ (by omega) ha (by omega)).sub h₁).cross_zero
        ((F _ _ (by omega) hc (by omega)).sub h₁) he)
    rcases triple_independent hx ht with h|h
    · obtain ⟨p,hm,he⟩ := intersection_complete H F hl hj h₀ hi ha h
      exact ⟨_,List.mem_append_left _ hm,he⟩
    obtain ⟨p,hm,he⟩ := intersection_complete H F hl hj h₀ hk hc h
    exact ⟨_,List.mem_append_right _ hm,he⟩

theorem candidates_complete (hl : 2 ≤ j) (hj : j < m.length) (hb : b < n m j)
    {s : Scheme} (hs : usable m f j b s = true) :
    ∃ p ∈ candidates m f j b s, p.At (w j b) := by
  obtain ⟨p,hp,he⟩ := raw_complete H F hl hj hb hs
  refine ⟨p,List.mem_filter.mpr ⟨hp,?_⟩,he⟩
  rw [viable]
  split
  · have h₁ := H.pos (j-1) (by omega)
    rw [Bool.and_eq_true]
    exact ⟨he.above (H.height _ _ (by omega) hj hb),
      (F _ _ (by omega) h₁ (by omega)).ordered he (H.order _ _ _ _ (by omega) hj h₁ hb)⟩
  exact (he.sub (F _ _ hj (by omega) (by omega))).above
    (by rw [Complex.sub_im];exact sub_pos.mpr (H.radial _ _ _ (by omega) hj (by omega) hb))

end MixCert

end Directions.Critical
