/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedRadii

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The short extension test when four points on the first spoke are retained. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

abbrev LongTree := List ((V × V) × Tree)

def longCheck (f : ℕ → ℕ → V) (t : LongTree) : Bool :=
  (pairs f).all (fun e => t.any (fun q => e.1.matchesAt q.1.1 && e.2.matchesAt q.1.2)) &&
  t.all (fun q => verify [] false 5 [4,1,1] (fill f q.1) q.2)

theorem long_prefix (H : MixedWindow m w false) (h₀ : n m 0=4) (h₁ : n m 1=1)
    (hl : 3 ≤ m.length) : Active [4,1,1] m := by
  refine ⟨⟨by decide,hl,?_,?_,?_⟩,h₀.symm⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact h₀.ge
    · exact h₁.ge
    exact H.pos _ hl
  intro i hi hh
  simp only [List.length_cons,List.length_nil] at hh
  rw [show i=1 by omega]
  exact h₁.symm

theorem long_sound (H : MixedWindow m w false) (hw : 7 ≤ m.sum ∧ m.sum ≤ 10)
    (ha : Active [4,1,1] m) (F : Fits [2,1,1] w f) {t : LongTree}
    (hc : longCheck f t = true) : ∀ i, 0 < i → i < m.length → n m i=1 ∧ (w i 0).im=1 := by
  obtain ⟨e,he,hp,hq⟩ := pairs_complete (H.sub _ ha.toMixedPrefix) F
  simp only [longCheck,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at hc
  obtain ⟨q,hm,h₁,h₂⟩ := hc.1 e he
  have hf := filled (e:=q.1) F (hp.transfer h₁) (hq.transfer h₂)
  exact verify_sound (short:=false) H hw ha hf (hc.2 q hm)

end MixCert

end Directions.Critical
