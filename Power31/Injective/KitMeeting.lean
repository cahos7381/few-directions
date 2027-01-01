/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

def start (D : Kit x L) := (eventually_atTop.mp D.stages).choose

theorem begins (D : Kit x L) {n : ℕ} (h : D.start ≤ n) : D.Stage n :=
  (eventually_atTop.mp D.stages).choose_spec n h

theorem start_pos (D : Kit x L) : 0 < (D.start:ℝ) := (D.begins le_rfl).pos

abbrev gap (D : Kit x L) := Second.level D.K

theorem gap_pos (D : Kit x L) : 0 < D.gap := Second.level_pos _

theorem Stage.hold (h : D.Stage n) (ha : a ∈ D.W) (ht : |whenAt x L a| ≤ 2*n) :
    ∃ p q, D.Good n p ∧ D.Good n q ∧ joins x L p q a ∧
      D.gap ≤ |along x L p-along x L q| ∧ |exposed a p| ≤ 3/2*n := by
  obtain ⟨p,q,hp,hq,he,hg,hu,hv⟩ := stock_pair h.seen h.starts ha ht h.small
  exact ⟨p,q,⟨h.inner (by linarith only [Bands.low p a,hu,ht,h.pos]),hp⟩,
    ⟨h.inner (by linarith only [Bands.low q a,hv,ht,h.pos]),hq⟩,he,hg,hu⟩

theorem meeting (D : Kit x L) (ha : a ∈ D.W) (ht : (D.start:ℝ) < |whenAt x L a|) :
    ∃ p q f, D.gap ≤ |along x L p-along x L q| ∧ joins x L p q a ∧
      D.Rack D.W (exposed a p) (whenAt x L a) {p,q,p} f := by
  let n := ⌊|whenAt x L a|⌋₊
  have hs := D.begins (Nat.le_floor ht.le)
  have hn : (1:ℝ) ≤ n := by
    have hn' : 0 < n := by exact_mod_cast hs.pos
    exact_mod_cast hn'
  have h₁ : (n:ℝ) ≤ |whenAt x L a| := Nat.floor_le (abs_nonneg _)
  have h₂ : |whenAt x L a| ≤ 2*n := by
    have h₀ : |whenAt x L a| < n+1 := Nat.lt_floor_add_one _
    linarith only [h₀,hn]
  obtain ⟨p,q,hp,hq,he,hg,hu⟩ := hs.hold ha h₂
  have hf : D.FrameTime n (exposed a p) (whenAt x L a) := by
    refine ⟨h₁,?_,?_⟩
    · linarith only [h₂,mul_le_mul_of_nonneg_right D.min_square hs.pos.le]
    linarith only [hu,h₁,hs.pos]
  have ht' := hf.nonzero hs
  have aim (p : people x L) : D.aim (exposed a p) (whenAt x L a) p := by
    left
    rw [display,exposed,sub_sub_cancel,mul_div_cancel_left₀ _ ht']
  obtain ⟨f,hf'⟩ := select_good hs hf (aim p)
    ((exposed_eq D.drawn.toNormal he).symm ▸ aim q) (aim p) hp hq hp
  exact ⟨p,q,f,hg,he,hf'⟩

theorem shorten (D : Kit x L) (a : labels x L) (ha : a ∈ D.W)
    (ht : (D.start:ℝ) < |whenAt x L a|) :
    ∃ p q, p ≠ q ∧ joins x L p q a ∧
      frame x L {b | b ∈ D.W ∧ |whenAt x L b| < |whenAt x L a|} {p,q} := by
  obtain ⟨p,q,f,_,he,hf⟩ := D.meeting ha ht
  exact ⟨p,q,edge_ne he,he,hf.marked (by rw [Set.pair_subset_iff]; simp) (fun _ hb hh => ⟨hb,hh⟩)⟩

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
