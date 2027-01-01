/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricRealize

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

open IntermediateField
variable {U : Finset ℂ} {i : Fin d} {m n : ℕ}

theorem exclude {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hl : Tendsto u l (𝓝 a)) (hu : Tendsto u l atTop) : False := by
  obtain ⟨i,hi,hi'⟩ := ((hl.eventually (gt_mem_nhds (show a<a+1 by linarith))).and
    (hu.eventually (eventually_ge_atTop (a+1)))).exists
  exact hi.not_ge hi'

theorem rigidity (he : ∀ z∈T,z.2≠0) (hd : 1≤d) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) {mark : ℕ → Bool} (ha : 0<a)
    (hl : Tendsto (fun k : ℕ =>
      Free.value d (u k) (leastExcess T (u k) (mark (u k)))) atTop (𝓝 a)) :
    Admissible T ∧ Law T d true ∧ ∃ D : ℕ, 0<D ∧ a=Free.cost d D ∧ Free.limitAt T d D := by
  rcases trichotomy he hd with hz|⟨ht,hr,D,hD,h⟩|⟨_,_,h⟩
  · have h₀ := tendsto_nhds_unique hl ((hz mark).comp hu)
    simp [Free.cost] at h₀
    exact (ha.ne h₀.symm).elim
  · exact ⟨ht,hr,D,hD,tendsto_nhds_unique hl ((h mark).comp hu),h⟩
  exact (exclude hl ((h mark).comp hu)).elim

theorem positive_order (he : ∀ z∈T,z.2≠0) (hd : 1≤d) (hD : 0<D)
    (hl : Free.limitAt T d D) : Admissible T ∧ Law T d true := by
  rcases trichotomy he hd with hz|⟨ht,hr,_⟩|⟨_,_,hu⟩
  · exact (hD.ne' (hl.unique hd hz)).elim
  · exact ⟨ht,hr⟩
  exact (exclude (hl (fun _ => false)) (hu _)).elim

theorem divergence_iff (he : ∀ z∈T,z.2≠0) (hd : 1≤d) :
    Diverges T d ↔ Admissible T ∧ ∃ s b,d<s ∧ Law T s b := by
  constructor
  · intro hu
    rcases trichotomy he hd with hz|⟨_,_,_,_,hl⟩|⟨ht,h,_⟩
    · exact (exclude (hz (fun _ => false)) (hu _)).elim
    · exact (exclude (hl (fun _ => false)) (hu _)).elim
    exact ⟨ht,h⟩
  rintro ⟨_,_,_,hs,hl⟩
  exact larger hl hs


end Toric

end ComplexGap

end Directions.Critical
