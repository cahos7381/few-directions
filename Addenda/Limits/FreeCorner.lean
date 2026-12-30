module

public import Addenda.Limits.FreeMass

/-!
# Each vertex must rise above a minimum in exactly one coordinate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

def lowest (L : Mark → ℂ → ℤ) (X Y : Finset ℂ) (D : ℂ → ℤ) :=
  ∀ t ∈ Y, low L X t (D t)

theorem Setup.degree_zero (g : Setup h p Y X r W L) (hx : x ∈ X) :
    ∑ t ∈ Y, pos L x t = 0 := by
  obtain ⟨_,_,hl⟩ := g.chart
  exact (hl (x,true) (mem_marks.mpr hx)).1

theorem Setup.rise (g : Setup h p Y X r W L) (hl : lowest L X Y D) (hx : x ∈ X) :
    ∃ t ∈ Y, D t < pos L x t := by
  have hh (y) (hy : y ∈ X) (t) (ht : t ∈ Y) : D t ≤ pos L y t :=
    (hl t ht).1 (y,true) (mem_marks.mpr hy)
  by_contra! hn
  have he : ∑ t ∈ Y, D t = 0 := by
    rw [←g.degree_zero hx]
    exact sum_congr rfl fun t ht => le_antisymm (hh _ hx t ht) (hn _ ht)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0<Y.card by rw [g.ind.size];decide)
  apply g.nonconstant (e:=D) ht (hl _ ht)
  intro y hy i hi
  have hs := (mem_filter.mp hy).1
  exact ((sum_eq_sum_iff_of_le (hh y hs)).mp (he.trans (g.degree_zero hs).symm) i hi).symm

theorem Setup.lonely (g : Setup h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d')
    (hx : x ∈ X) (he : d' < pos L x t) :
    W x = 1 ∧ layer X L t d' true = X.erase x := by
  let A := layer X L t d' true
  have hs : A ⊆ X := filter_subset ..
  have hx' : x ∈ X \ A := mem_sdiff.mpr ⟨hx,fun h => he.ne' (mem_filter.mp h).2⟩
  have h₁ := sum_sdiff (f:=W) hs
  have h₂ := g.mass ht hm
  have hb : ∑ i ∈ X \ A, W i ≤ 1 := by
    dsimp [A] at *
    have := g.tile.weight
    omega
  have hw := single_le_sum (f:=W) (fun _ _ => Nat.zero_le _) hx'
  have hc := mass_bound g.tile (show X \ A ⊆ X from sdiff_subset)
  have hz : X \ A = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx')
    (by rw [card_singleton];omega) |>.symm
  have hf : A = X.erase x := by
    rw [←sdiff_singleton_eq_erase,←hz]
    ext i
    simp only [mem_sdiff]
    exact ⟨fun hi => ⟨hs hi,fun h => h.2 hi⟩,fun ⟨hi,he⟩ => by_contra fun hn => he ⟨hi,hn⟩⟩
  exact ⟨by have := g.tile.nz _ hx;omega,hf⟩


theorem Setup.four (g : Setup h p Y X r W L) : X.card = 4 ∧ ∀ x ∈ X, W x=1 := by
  choose D hD using g.first
  have hl : lowest L X Y D := fun t _ => hD t
  have hw (x) (hx : x ∈ X) : W x=1 := by
    obtain ⟨t,ht,he⟩ := g.rise hl hx
    exact (g.lonely ht (hD _) hx he).1
  refine ⟨?_,hw⟩
  obtain ⟨x,hx⟩ := g.tile.pos
  obtain ⟨t,ht,he⟩ := g.rise hl hx
  have hz := g.mass ht (hD _)
  rw [(g.lonely ht (hD _) hx he).2,sum_congr rfl
    (show ∀ i ∈ X.erase x, W i=1 from fun i hi => hw _ (mem_erase.mp hi).2),sum_const,
    card_erase_of_mem hx,smul_eq_mul,mul_one] at hz
  have := g.tile.size
  omega

structure Match (X Y : Finset ℂ) (L : Mark → ℂ → ℤ) (D : ℂ → ℤ) (s : ℂ → ℂ) : Prop where
  bottom : lowest L X Y D
  bij : Set.BijOn s ↑X ↑Y
  peak : ∀ x ∈ X, D (s x) < pos L x (s x)

theorem Setup.matching (g : Setup h p Y X r W L) : ∃ D s, Match X Y L D s := by
  choose D hD using g.first
  have hl : lowest L X Y D := fun t _ => hD t
  choose! s hs he using fun x (hx : x ∈ X) => g.rise hl hx
  have hm : Set.MapsTo s ↑X ↑Y := fun _ hx => hs _ hx
  have hi : Set.InjOn s ↑X := by
    intro x hx y hy hxy
    by_contra hn
    have hh : y ∈ layer X L (s x) (D (s x)) true := by
      rw [(g.lonely (hs _ hx) (hD _) hx (he _ hx)).2]
      exact mem_erase.mpr ⟨Ne.symm hn,hy⟩
    rw [hxy] at hh
    exact (he _ hy).ne' (mem_filter.mp hh).2
  exact ⟨D,s,hl,⟨hm,hi,surjOn_of_injOn_of_card_le _ hm hi (by rw [g.ind.size,g.four.1])⟩,he⟩

end Generic

end Trace

end Directions
