module

public import Directions.Occupancy.RichPiece

/-!
# Controlling repetitions by a common trace rather than by an equation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


open Scene Scene.Pull Table
variable {G : ℕ × ℂ → Finset ℂ}

def rate (G : ℕ × ℂ → Finset ℂ) (F : Finset (ℕ × ℂ)) (e : ℕ × ℂ) :=
  (F.filter fun i => G i=G e).card

structure Pieces (b : Table I R n q) (F : Finset (ℕ × ℂ)) (O : Finset ℂ)
    (Q : ℕ × ℂ → Coeff) (A G : ℕ × ℂ → Finset ℂ) : Prop where
  many : ∀ e ∈ F, 10 ≤ b.hits e
  piece : ∀ e ∈ F, Piece O (Q e) (A e) (G e)

variable (p : Scene.Pull a b E O Q A H)
include p

theorem build (hs : F ⊆ E) (hc : ∀ e ∈ F, 10 ≤ b.hits e) :
    ∃ G, Pieces b F O Q A G := by
  have ha := a.sep.mono (coe_subset.mpr p.set)
  have hh (e) (he : e ∈ F) :=
    choose_piece ha (p.nz e (hs he)) (p.zero e (hs he)) (p.sub e (hs he))
      ((hc _ he).trans (p.cover _ (hs he)))
  choose! G hG using hh
  exact ⟨G,hc,hG⟩

theorem amount (hs : F ⊆ E) (g : Pieces b F O Q A G) (he : e ∈ F) :
    5 ≤ (A e ∩ G e).card := by
  have := p.cover e (hs he)
  have := g.many e he
  have := (g.piece _ he).large
  omega

theorem control (hs : F ⊆ E) (g : Pieces b F O Q A G) (he : e ∈ F) :
    rate G F e ≤ copies a I Q e := by
  let T := F.filter fun i => G i=G e
  have hf : T ⊆ F := filter_subset ..
  have hn : T ⊆ neighbours F Q A e := by
    intro f h
    obtain ⟨h',hh⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨h',(amount p hs g he).trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨ha,hx⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨ha,(g.piece f h').zero _ (hh.symm ▸ hx)⟩
  change T.card ≤ (a.support I (Q e)).card+12
  by_cases hg : General (locus P (Q e))
  · exact ((card_le_card hn).trans (p.ordinary (hs he) hs hg)).trans (Nat.le_add_right ..)
  apply le_trans _ ((a.touching p.rows (p.nz e (hs he)) hg).trans (Nat.le_add_left ..))
  apply card_le_card_of_injOn Prod.fst
  · intro f h
    rcases p.neighbor (hs he) hs (hn h) with he'|he'
    · have hi := p.index (hs (hf h))
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (a.tri f.1).card by rw [a.tri_card (p.rows _ hi)];decide)
      exact mem_filter.mpr ⟨hi,x,hx,(he' x).mp (p.vertex f (hs (hf h)) x hx)⟩
    exact he'.2
  intro i hi j hj hij
  apply p.identify i (hs (hf hi)) j (hs (hf hj)) hij (A i ∩ G i) inter_subset_left
    (le_trans (by decide : 2 ≤ 5) (amount p hs g (hf hi)))
  intro x hx
  apply (g.piece j (hf hj)).zero
  have hv : G i=G j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  rw [←hv]
  exact (mem_inter.mp hx).2

end Rich

end Views

end Directions
