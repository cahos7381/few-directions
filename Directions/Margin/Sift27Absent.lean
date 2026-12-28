module

public import Directions.Margin.Sift27Cap

/-!
# Counting the missing codes of all marked neighbors in a row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}

variable {E : Finset (ℂ × ℂ)}

def adjacent (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (x : ℂ) :=
  P.filter fun y => (x,y) ∈ E

def marked (P A : Finset ℂ) (E : Finset (ℂ × ℂ)) (x : ℂ) :=
  (adjacent P E x).filter fun y => y ∈ A

def absent (P : Finset ℂ) (q : ℝ) (t : ℂ → ℝ) (R : ℝ) (d x : ℂ) :=
  outerBall (codes P) q t d \ (neighbors P t R d x).image (fan x)

/-- The two codes from the companion of x are absent from the original row. -/
def Saved (P A : Finset ℂ) (s : ℂ → ℂ) (q : ℝ) (t : ℂ → ℝ) (R : ℝ)
    (d : ℂ) (E : Finset (ℂ × ℂ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (x,y) ∈ E →
    fan (s x) y ∈ absent P q t R d x ∧ fan (s x) (s y) ∈ absent P q t R d x

theorem adjacent_sub (h : E ⊆ links P A r t R d) (x : ℂ) :
    adjacent P E x ⊆ neighbors P t R d x :=
  fun _ hy => links_row (h (mem_filter.mp hy).2)

theorem marked_sub (P A : Finset ℂ) (E : Finset (ℂ × ℂ)) (x : ℂ) :
    marked P A E x ⊆ A := fun _ hy => (mem_filter.mp hy).2

theorem extra_absent (g : Geometry P a q R B) (hr : Rows P A a q R s r Y)
    (hE : E ⊆ links P A r t R d) (hs : Saved P A s q t R d E)
    (hx : x ∈ A) (hy : y ∈ marked P A E x) :
    (marked P A E x).card + 1 ≤ (absent P q t R d x).card := by
  let W := insert (s y) (marked P A E x)
  have hya := marked_sub P A E x hy
  have hxy := (mem_filter.mp (mem_filter.mp hy).1).2
  have hm := (hr.row x hx).mate
  have hn := (hr.row y hya).mate
  have hS : s x ≠ s y := by
    intro heq
    have hlen := (mem_neighbors.mp (links_row (hE hxy))).2.1
    have ht := norm_sub_le_norm_sub_add_norm_sub y (s y) x
    have hc := mate_short g hr hx
    rw [norm_sub_rev y (s y)] at ht
    rw [heq] at hc
    linarith [mate_short g hr hya]
  have hW : W ⊆ P := insert_subset (mem_sdiff.mp hn).1 ((marked_sub P A E x).trans hr.sub)
  have hnot : s x ∉ W := by
    intro h
    exact (mem_sdiff.mp hm).2 (marked_sub P A E x ((mem_insert.mp h).resolve_left hS))
  have him : W.image (fan (s x)) ⊆ absent P q t R d x := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hz with h|hz'
    · exact h.symm ▸ (hs x hx y hya hxy).2
    · exact (hs x hx z (marked_sub P A E x hz')
        (mem_filter.mp (mem_filter.mp hz').1).2).1
  have hcard := card_le_card him
  have hny : s y ∉ marked P A E x := fun h => (mem_sdiff.mp hn).2 (marked_sub P A E x h)
  rw [card_image_of_injOn (g.general.fan_injective (mem_sdiff.mp hm).1 hW hnot),
    card_insert_of_notMem hny] at hcard
  exact hcard

theorem absent_size (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hd : d ∈ T) (hx : x ∈ P) :
    (absent P q t R d x).card + (neighbors P t R d x).card =
      (outerBall (codes P) q t d).card := by
  have hsub : (neighbors P t R d x).image (fan x) ⊆ outerBall (codes P) q t d := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact h.inner_outer g.positive g.one hd (mem_neighbors.mp hy).2.2
  have hn : neighbors P t R d x ⊆ P := filter_subset _ _
  unfold absent
  rw [card_sdiff_of_subset hsub]
  have he := card_image_of_injOn (g.general.fan_injective hx hn (not_own P t g.radius d x))
  rw [← he]
  exact Nat.sub_add_cancel (card_le_card hsub)

theorem row_price (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) (hd : d ∈ T) (hl : little (codes P) a q t d)
    (hE : E ⊆ links P A r t R d) (hs : Saved P A s q t R d E)
    (hx : x ∈ A) :
    ((adjacent P E x).card:ℝ) + (marked P A E x).card ≤ price (codes P) a q t d := by
  have hc := card_le_card (adjacent_sub hE x)
  apply le_trans _ (price_base ..)
  rcases (marked P A E x).eq_empty_or_nonempty with hem|⟨y,hy⟩
  · rw [hem,card_empty,Nat.cast_zero,add_zero]
    rcases (adjacent P E x).eq_empty_or_nonempty with h₀|⟨y,hy⟩
    · rw [h₀,card_empty,Nat.cast_zero]; linarith [h.count_two g.positive g.one hd]
    · exact (Nat.cast_le.mpr hc).trans (row_capacity g h hr hd hl hx
        (links_admit (hE (mem_filter.mp hy).2) hx))
  · have h₁ := extra_absent g hr hE hs hx hy
    have h₂ := absent_size g h hd (hr.sub hx)
    unfold count
    rw [le_sub_iff_add_le]
    exact_mod_cast (show (adjacent P E x).card + (marked P A E x).card + 1 ≤
      (outerBall (codes P) q t d).card by omega)

end Directions.BandGap.Sift
