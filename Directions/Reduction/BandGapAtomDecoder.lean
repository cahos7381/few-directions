module

public import Directions.Reduction.BandGapAtomColors

/-!
# Local coloring near observed targets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {P : Finset ℂ} {Q L : ℕ} {R ε : ℝ}

theorem cap_colors {α : Type} {c : ℂ → α}
    (hc : ∀ D ⊆ P, (∀ x ∈ D, ∀ y ∈ D, c x = c y) → (D.card:ℝ) ≤ ε*P.card)
    (hk : 2*(Q:ℝ)*L*ε ≤ 1) : SmallCells P Q L c := by
  intro u
  let D := P.filter fun x => c x = u
  have hd (p) (hp : p ∈ D) (z) (hz : z ∈ D) : c p = c z :=
    (mem_filter.mp hp).2.trans (mem_filter.mp hz).2.symm
  have hh := hc D (filter_subset _ _) hd
  have hy : 2*(Q:ℝ)*D.card*L ≤ P.card := by
    have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(Q:ℝ)*L)
    have h₂ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card)
    linarith
  exact_mod_cast hy

theorem near_byTarget (he : Near K δ e) (hr : δ ≤ R) :
    byTarget (Prod.snd '' K) R e.2 := by
  obtain ⟨f,hf,hd⟩ := he
  refine ⟨f.2,⟨f,hf,rfl⟩,?_⟩
  rw [Prod.dist_eq] at hd
  exact ((le_max_right _ _).trans_lt hd).trans_le hr

theorem selective_decodes {T : Finset ℝ} (hp : Regular P) (hr : 0 < R)
    (hs : Stable K δ (R/2)) (hd : 0 < δ) (hr' : δ ≤ R) (ht : Resolves T δ) :
    Decodes P (closePairs P K δ) L T
      (selective P (Prod.snd '' K) R) (phase (R/2)) := by
  intro e he f hf hc hg hx ha
  have hm := close_decodes hp hs hd (by positivity) ht e he f hf hc hg hx ha
  have he' := near_byTarget (mem_filter.mp he).2 hr'
  have hf' := near_byTarget (mem_filter.mp hf).2 hr'
  rw [selective, ite_eq_left he', selective, ite_eq_left hf', hm]

theorem stable_shrink (hs : Stable K δ r) (he : ε ≤ δ) : Stable K ε r := by
  intro e f hx hy h₁ h₂
  obtain ⟨a,ha,he'⟩ := hx
  obtain ⟨b,hb,hf'⟩ := hy
  exact hs e f ⟨a,ha,he'.trans_le he⟩ ⟨b,hb,hf'.trans_le he⟩ h₁ (h₂.trans_le he)

end BandGap

end Directions
