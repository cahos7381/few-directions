module

public import Addenda.Angles.ChordFiveAxis

/-!
# Five equal chords in odd order and a four-chord lower example
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Five

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Four

theorem polygon (hl : Limit k) (hF : ¬round F) (ho : Odd h) (hs : P ⊆ roots h)
    (r : ℝ) (hr : 0 < r) : (unordered (P.image F) r).card ≤ k := by
  have hu := root_limit hl hF ho hs r hr
  rw [count_twice] at hu
  omega

theorem strict (hl : Limit k) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      2*(lines P).card+3 < 3*P.card → Odd (lines P).card → ¬OnRound P →
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ k) ∧
        P.card * (P.card-1) ≤ 2*k * (lengths P).card := by
  obtain ⟨N,h⟩ := jamison_sharp_rigidity
  refine ⟨max 1 N,?_⟩
  intro P hg hn hm ho hr
  have hp := rooted hl (h P hg (by omega) hm) (by omega) hr ho
  refine ⟨?_,quadratic_count hp⟩
  intro r hpos
  have hu := hp r hpos
  rw [count_twice] at hu
  omega

theorem lower (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ (lines P).card = P.card ∧ Odd (lines P).card ∧
      General P ∧ ¬OnRound P ∧ 2*(lines P).card+3 < 3*P.card ∧
      (∀ r : ℝ, 0 < r → (unordered P r).card ≤ 4) ∧
      (unordered P (Real.sqrt 5)).card = 4 := by
  let h := 5*(2*N+1)
  have hh : 5 ≤ h := by unfold h; omega
  have ho : Odd h := (by decide : Odd 5).mul ⟨N,rfl⟩
  obtain ⟨ha,hb,hg,hr⟩ := stretch_properties hh
  refine ⟨stretched h,?_,hb.trans ha.symm,hb.symm ▸ ho,hg,hr,?_,stretched_four ho (dvd_mul_right ..)⟩
  · rw [ha]; unfold h; omega
  rw [ha,hb]
  omega

end Chord.Five

end Directions
