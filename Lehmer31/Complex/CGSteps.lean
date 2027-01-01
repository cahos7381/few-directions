/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGNear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Bookkeeping for finite sets admitting many approximate affine symmetries. -/

variable {A B : Finset ℂ} {r s : ℕ} {q a b t u : ℂ}

def Step (A : Finset ℂ) (r : ℕ) (t : ℂ) := Near A r fun x => x+t

theorem Step.mono (ht : Step A r t) (h : r≤s) : Step A s t := Near.mono ht h

theorem Step.zero (A : Finset ℂ) : Step A 0 0 := by
  simpa [Step,Function.id_def] using Near.refl A

theorem Step.add (ht : Step A r t) (hu : Step A s u) : Step A (r+s) (t+u) := by
  have h := Near.comp hu ht
  simpa only [Step,Function.comp_def,add_assoc,Nat.add_comm s r] using h

theorem Step.neg (ht : Step A r t) : Step A r (-t) :=
  Near.inv ht (by intro x; simp) (by intro x; simp)

theorem Step.sub (ht : Step A r t) (hu : Step A s u) : Step A (r+s) (t-u) := by
  rw [sub_eq_add_neg]
  exact ht.add hu.neg

theorem Step.twice (ht : Step A r t) : Step A (r+r) (2*t) := by
  rw [two_mul]
  exact ht.add ht

def Action (A : Finset ℂ) (r : ℕ) (q : ℂ) : Prop :=
  ∃ b : ℂ, q≠0 ∧ Near A r (fun x => q*x+b)

theorem Action.scale (hq : Action A r q) (ht : Step A s t) : Step A (s+2*r) (q*t) := by
  obtain ⟨b,hn,h⟩ := hq
  apply Step.mono _ (show r+s+r ≤ s+2*r by omega)
  apply shift (h.comp ht) h (onto hn b)
  intro x
  simp only [Function.comp_apply]
  ring

theorem Step.commutator (ha : a≠0) (hq : q≠0)
    (hf : Near A r (fun x => q*x+b)) (hg : Near A r (fun x => a*x+t)) :
    Step A (4*r) ((q-1)*t-(a-1)*b) := by
  apply Step.mono _ (show r+r+(r+r) ≤ 4*r by omega)
  apply shift (hf.comp hg) (hg.comp hf) ((onto ha t).comp (onto hq b))
  intro x
  simp only [Function.comp_apply]
  ring

theorem Step.separated {a' u' : ℂ} (ha : Action A r a) (ha' : Action A r a')
    (hb : Action A r b) (hu : Step A s u) (hu' : Step A s u') (ht : Step A s t) :
    Step A (6*(s+2*r)) ((a-a')*t + 2*(u-u')*b) := by
  rw [sub_mul,mul_assoc,mul_comm (u-u') b,mul_sub b]
  exact (((ha.scale ht).sub (ha'.scale ht)).add ((hb.scale hu).sub (hb.scale hu')).twice).mono
    (by omega)

end ComplexGap

end Directions.Critical
