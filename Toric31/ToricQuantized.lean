/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricLarge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

open GrowthTypes
variable {s D : ℕ} {b : Bool}

/-- All active templates at the corrected scale, with any choice
of anchor and any second point at a distinct height. -/
theorem pure_profile (ht : Admissible T) (hl : Law T d true) (h : Base T p z) :
    ∃ (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid d)) (D : ℕ),
      Coordinates (ratios T p) q f B ∧ 0<D ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((D:ℝ)/d.factorial)) ∧
      0<rank T p z*f.totient*D ∧ Free.limitAt T d (rank T p z*f.totient*D) := by
  obtain ⟨q,f,B,hc⟩ := anchored h ht hl
  have hn := Levels.Strip.not_flat ht
  obtain ⟨D,hD,hg,he⟩ := geometry h hn hc hl.positive
  exact ⟨q,f,B,D,hc,hD,hg,
    Nat.mul_pos (Nat.mul_pos (positive h hn) (Nat.totient_pos.mpr hc.pos)) hD,he⟩

theorem pure_integer (ht : Admissible T) (hl : Law T d true) :
    ∃ D : ℕ, 0<D ∧ Free.limitAt T d D := by
  obtain ⟨p,hp,z,hz,hi⟩ := ht.ratio
  have hd : p.2≠z.2 := fun he => hi.ne_one (by rw [he,div_self (ht.external _ hz)])
  obtain ⟨_,_,_,_,_,_,_,hD,he⟩ := pure_profile ht hl ⟨ht.external,hp,hz,hd⟩
  exact ⟨_,hD,he⟩

theorem trichotomy (he : ∀ z∈T,z.2≠0) (hd : 1≤d) :
    Free.limitAt T d 0 ∨
    (Admissible T ∧ Law T d true ∧ ∃ D : ℕ, 0<D ∧ Free.limitAt T d D) ∨
    (Admissible T ∧ (∃ s b, d<s ∧ Law T s b) ∧ Diverges T d) := by
  by_cases ht : Admissible T
  · obtain ⟨⟨s,b⟩,hl,_⟩ := unique_order ht
    change Law T s b at hl
    rcases lt_trichotomy s d with hs|rfl|hs
    · exact Or.inl (Free.strict_decay hl hs)
    · cases b
      · exact Or.inl (Free.uncorrected hl)
      exact Or.inr (Or.inl ⟨ht,hl,pure_integer ht hl⟩)
    exact Or.inr (Or.inr ⟨ht,⟨s,b,hs,hl⟩,larger hl hs⟩)
  exact Or.inl (Free.inactive he ht hd)

/-- Quantization at every corrected logarithmic scale. -/
theorem all_limits (he : ∀ z∈T,z.2≠0) (hd : 1≤d) :
    (∃! D : ℕ, Free.limitAt T d D) ∨ Diverges T d := by
  have h (D : ℕ) (hl : Free.limitAt T d D) : ∃! r, Free.limitAt T d r :=
    ⟨D,hl,fun _ hh => hh.unique hd hl⟩
  rcases trichotomy he hd with hz|⟨_,_,D,_,hl⟩|⟨_,_,hu⟩
  · exact Or.inl (h 0 hz)
  · exact Or.inl (h D hl)
  exact Or.inr hu


end Toric

end ComplexGap

end Directions.Critical
