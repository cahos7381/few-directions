module

public import Directions.NearMinimum.SpreadCut

/-!
# Many observations in a common block of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}

def nearby (D : Finset ℝ) (V : ℕ → Finset ℂ) (d₁ : ℕ → Tri) (L i : ℕ) :=
  (V i).filter fun p => (d₁ i).slopes p ∈ closeSet D L

theorem Diagram.small_palette (a : Diagram P I) (D : Finset ℝ) (V : ℕ → Finset ℂ) (hl : 0<L) :
    (a.spectrum (nearby D V a.d L)).card ≤ D.card*L^2 := by
  have hmod : ∀ t ∈ D, rank D t % L ∈ range L :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hl)
  have hc := Blocks.triples_upper (f := groupIndex D L) hmod
    (fun _ hx _ hy hb he => rank_recover hx hy hb he)
  rw [card_range] at hc
  apply le_trans _ hc
  apply card_le_card
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hp).2

theorem Diagram.enough (a : Diagram P I) (ho : O ⊆ P) (hl : 0<L)
    (he : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hc : ∀ i ∈ I, ∀ p ∈ V i, ∀ x ∈ (a.d i).pts, slope p x ∈ D)
    (hh : Stabbing I a.d O h) :
    mass I V ≤ mass I (nearby D V a.d L) + (1+D.card/L)*(h*O.card) := by
  obtain ⟨wgt,hw,hs⟩ := hh
  choose! J hj hj' using (fun (p : ℂ) (hp : p ∈ O) => a.short_at D (ho hp) hl (hw _ hp))
  let bad := fun i => O.filter fun p => i ∈ J p
  have hcard (i) (hi : i ∈ I) : (V i).card ≤ (nearby D V a.d L i).card + (bad i).card := by
    have hsub : V i ⊆ nearby D V a.d L i ∪ bad i := by
      intro p hp
      by_cases hm : i ∈ J p
      · exact mem_union_right _ (mem_filter.mpr ⟨he i hi hp,hm⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,hj' _ (he i hi hp) i hi hm
        (hu i hi p hp).2 (hc i hi p hp)⟩)
    exact (card_le_card hsub).trans (card_union_le ..)
  have ht := sum_le_sum hcard
  rw [sum_add_distrib] at ht
  apply ht.trans
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  have he (i) (_ : i ∈ I) : (bad i).card = ∑ p ∈ O, if i ∈ J p then 1 else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_le_card (show (I.filter fun i => i ∈ J p) ⊆ J p from
    fun _ hi => (mem_filter.mp hi).2)).trans (hj _ hp)

end Spread

end Views

end Directions
