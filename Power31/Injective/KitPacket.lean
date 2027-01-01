/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitNormalize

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

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

def ControlledFew (x : State B) (L : ℝ) (n : ℕ) (A U : people x L → ℝ) (ε H : ℝ) :=
  ∃ E : Finset (people x L), (E.card:ℝ) ≤ ε*n ∧
    ∀ p, |high x L p| ≤ 13*n → p ∉ E → MarkBound A U H p

theorem tight (D : Kit x L) (R : ℝ) (he : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ A U c,
      D.Governed n R A U c →
        ControlledFew x L n (fun i => A i/windowScale D.g) U ε H := by
  obtain ⟨δ,hδ,hb⟩ := D.loss_bound he
  let H := D.expense (windowCost D.g * R) R δ
  refine ⟨max 1 H,le_max_left ..,?_⟩
  filter_upwards [D.stages,hb] with n h h₀ A U c hg
  obtain ⟨C,hC⟩ := pools h (center h)
  refine ⟨D.lost n C δ,h₀ _ hC,?_⟩
  intro p hp hs
  have hm := hg.error h hC hδ hp hs
  exact ⟨le_max_of_le_right hm.1,le_max_of_le_right hm.2⟩

attribute [local irreducible] velocity

structure Packet (D : Kit x L) where
  N : ℕ → ℕ
  A : ℕ → people x L → ℝ
  U : ℕ → people x L → ℝ
  c : ℕ → labels x L → ℝ
  grows : Tendsto N atTop atTop
  pos : ∀ n, 0 < N n
  eq : ∀ n, macro_tangent x L (N n) (A n) (U n) (c n)
  tight : ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ n : ℕ in atTop,
    ControlledFew x L (N n) (A n) (U n) ε H
  unit : ∀ n, D.Bound (c n) (N n) 1
  witness : ∀ n, WindowWitness (whenAt x L) (c n) D.W (N n)

theorem packet (D : Kit x L) (hn : ¬Rigidity x L) : Nonempty (Packet D) := by
  obtain ⟨R,_,hr⟩ := D.differs hn
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hr.and (eventually_gt_atTop 0))
  let N := fun n : ℕ => n+k
  have hg : Tendsto N atTop atTop := tendsto_add_atTop_nat _
  have hh (n : ℕ) := hk (N n) (Nat.le_add_left ..)
  choose A U c h₁ h₂ h₃ using fun n => (hh n).1
  refine ⟨⟨N,fun n i => A n i/windowScale D.g,U,c,hg,fun n => (hh n).2,
    fun n => (h₁ n).macro,?_,h₂,h₃⟩⟩
  intro ε he
  obtain ⟨H,hH,hb⟩ := D.tight R he
  refine ⟨H,hH,?_⟩
  filter_upwards [hg.eventually hb] with n hs
  exact hs _ _ _ (h₁ n)

def Packet.sub (F : Packet D) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Packet D where
  N := F.N ∘ φ
  A := F.A ∘ φ
  U := F.U ∘ φ
  c := F.c ∘ φ
  grows := F.grows.comp hφ
  pos := fun n => F.pos (φ n)
  eq := fun n => F.eq (φ n)
  tight := by
    intro ε he
    obtain ⟨H,hH,hb⟩ := F.tight ε he
    exact ⟨H,hH,hφ.eventually hb⟩
  unit := fun n => F.unit (φ n)
  witness := fun n => F.witness (φ n)

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
