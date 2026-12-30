module

public import Addenda.Incidence.TrineReference

/-!
# Two distinct positions on each lowest layer for a triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}
namespace Study

variable (g : Study h Y X r W L)
include g

theorem begins (ht : t ∈ Y) (hm : Generic.low L X t d') :
    (Generic.layer X L t d' true).Nonempty := g.begin_at (by decide) (by decide) ht hm

theorem not_flat (ht : t ∈ Y) (hm : Generic.low L X t d')
    (hc : ∀ x ∈ Generic.layer X L t d' true, ∀ y ∈ Y, pos L x y = e y) : False := by
  have hs := sound_id g.ref.pos g.ref.sub
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Y.erase t).card by
    rw [card_erase_of_mem ht,g.ind.size];decide)
  have h₁ := g.tile.side (filter_subset ..) (begins g ht hm) true
  have h₂ := dot_ne (probe_sound hs z) e
  apply mul_ne_zero h₁ h₂
  rw [sum_mul,←g.face_zero ht hm (probe_sound hs z) (probe_sum g.ind.size hs ht hz)]
  apply sum_congr rfl
  intro x hx
  have ha : dot Y (probe z) e = dot Y (probe z) (pos L x) :=
    prod_congr rfl fun y hy => by rw [hc x hx y hy]
  rw [ha,pos]
  rfl

theorem layer_size (ht : t ∈ Y) (hm : Generic.low L X t d') : 2 ≤ (Generic.layer X L t d' true).card := by
  have hh := card_pos.mpr (begins g ht hm)
  by_contra hn
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (Generic.layer X L t d' true).card = 1 by omega)
  apply not_flat g (e:=pos L x) ht hm
  rw [hx];simp

theorem sum_zero (hx : x ∈ X) : ∑ t ∈ Y, pos L x t = 0 := by
  obtain ⟨_,_,hl⟩ := g.chart
  exact (hl (x,true) (mem_marks.mpr hx)).1

theorem rise (hl : lowest L X Y D) (hx : x ∈ X) :
    ∃ t ∈ Y, D t < pos L x t := by
  have hh (y) (hy : y ∈ X) (t) (ht : t ∈ Y) : D t ≤ pos L y t :=
    (hl t ht).1 (y,true) (mem_marks.mpr hy)
  by_contra! hn
  have he : ∑ t ∈ Y, D t = 0 := by
    rw [←sum_zero g hx]
    exact sum_congr rfl fun t ht => le_antisymm (hh _ hx t ht) (hn _ ht)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0<Y.card by rw [g.ind.size];decide)
  apply not_flat g (e:=D) ht (hl _ ht)
  intro y hy i hi
  have hs := (mem_filter.mp hy).1
  exact ((sum_eq_sum_iff_of_le (hh y hs)).mp (he.trans (sum_zero g hs).symm) i hi).symm

theorem three : 3 ≤ X.card := by
  choose D hD using g.first
  obtain ⟨x,hx⟩ := g.tile.pos
  obtain ⟨t,ht,he⟩ := rise g (D:=D) (fun t _ => hD t) hx
  have hs : Generic.layer X L t (D t) true ⊂ X :=
    (ssubset_iff_of_subset (filter_subset ..)).mpr ⟨x,hx,fun h => he.ne' (mem_filter.mp h).2⟩
  exact lt_of_le_of_lt (layer_size g ht (hD t)) (card_lt_card hs)

end Study

theorem TripleSet.outside (Q : TripleSet h Y) : key Y ∉ roots h := by
  intro he
  obtain ⟨_,g⟩ := Q.start (single Q.pos Q.ev he)
  have := Study.three g
  simp at this

end Trine

end Trace

end Directions
