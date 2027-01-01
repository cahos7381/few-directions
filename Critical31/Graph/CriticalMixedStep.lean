/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedScheme

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! One certified step of the rational search. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

inductive Plan where
  | stop (i : ℕ)
  | use (s : Scheme) (bad : List (V × Fail))

def inspect (m : List ℕ) (f : ℕ → ℕ → V) (full : Bool) (good : List V)
    (j b : ℕ) (cand : List V) (bad : List (V × Fail)) : Bool :=
  cand.all (fun p => good.any p.matchesAt || bad.any (fun e => p.matchesAt e.1)) &&
  bad.all (fun e => kill m (push f j b e.1) full e.2)

def check (m : List ℕ) (f : ℕ → ℕ → V) (full : Bool) (good : List V) : Plan → Bool
  | .stop i => kill m f full (.four i) && decide (i+3 < m.length-1)
  | .use s bad =>
    let j := m.length-1
    let b := n m j-1
    decide (2 ≤ j) && usable m f j b s &&
      inspect m f full good j b (candidates m f j b s) bad

def lastFit (m : List ℕ) (w : ℕ → ℕ → ℂ) (f : ℕ → ℕ → V) :=
  Apart m w f (m.length-1) (n m (m.length-1)-1)

def finish (m : List ℕ) (f : ℕ → ℕ → V) (p : V) :=
  push f (m.length-1) (n m (m.length-1)-1) p

theorem inspect_sound (H : MixedFacts m w full) (F : Apart m w f j b)
    {cand good : List V} {bad : List (V × Fail)}
    (hi : inspect m f full good j b cand bad = true)
    (hc : ∃ p ∈ cand, p.At (w j b)) : ∃ p ∈ good, p.At (w j b) := by
  obtain ⟨p,hp,ha⟩ := hc
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at hi
  have hh := hi.1 _ hp
  simp only [Bool.or_eq_true,List.any_eq_true] at hh
  rcases hh with ⟨q,hq,he⟩|⟨e,hh,he⟩
  · exact ⟨q,hq,ha.transfer he⟩
  exact (kill_sound H (F.push (ha.transfer he)) (hi.2 _ hh)).elim

theorem stop_sound (H : MixedFacts m w full) (F : lastFit m w f)
    (hh : kill m f full (.four i) = true) (hi : i+3 < m.length-1) : False := by
  simp only [kill,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  obtain ⟨⟨⟨hi',hf,h₁,h₂,h₃,h₄⟩,ha⟩,hb⟩ := hh
  exact H.no_four _ hi' hf h₁ h₂ h₃ h₄
    ⟨area_zero (F _ _ (by omega) (by omega) (by omega))
      (F _ _ (by omega) (by omega) (by omega)) (F _ _ (by omega) (by omega) (by omega)) ha,
     area_zero (F _ _ (by omega) (by omega) (by omega))
      (F _ _ (by omega) (by omega) (by omega)) (F _ _ (by omega) (by omega) (by omega)) hb⟩

theorem check_sound (H : MixedFacts m w full) (F : lastFit m w f)
    {good : List V} {plan : Plan} (hh : check m f full good plan = true) :
    ∃ p ∈ good, Fits m w (finish m f p) := by
  have hs := H.two
  have hp := H.pos (m.length-1) (by omega)
  cases plan with
  | stop i =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact (stop_sound H F hh.1 hh.2).elim
  | use s bad =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨hl,hu⟩,hi⟩ := hh
    obtain ⟨p,hm,he⟩ := inspect_sound H F hi
      (candidates_complete H F hl (by omega) (by omega) hu)
    exact ⟨p,hm,Apart.push F he⟩

end MixCert

end Directions.Critical
