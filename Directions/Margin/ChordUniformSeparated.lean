module

public import Directions.Margin.ChordUniformEven

/-!
# Uniform bounds for separated layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}
theorem separated_layer (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hsep : a ≠ b → ((a/b)^h)^2 ≠ 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (hl : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ if a=b then alongBound h else acrossBound h := by
  unfold alongBound acrossBound
  rcases Nat.even_or_odd h with he|ho
  · have hc := even_coordinates hF hr hh he ha hb hsep hx hy hl
    have hd := (double_cover (fun p hp => unit_ne (roots_unit hh (hx p hp)))
      (fun p hp => unit_ne (roots_unit hh (hy p hp)))).trans (Nat.mul_le_mul_left 2 hc)
    have hn := Nat.not_odd_iff_even.mpr he
    simp only [hn,↓reduceIte]
    split_ifs at hd ⊢ <;> omega
  simpa only [ho,↓reduceIte] using odd_layer hF hr ho ha hb hx hy hl

def separated (G : Finset ℂ) (h : ℕ) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, a ≠ b → ((a/b)^h)^2 ≠ 1

theorem row_cost (ha : a ∈ G) (h : ℕ) :
    (∑ b ∈ G, if a=b then alongBound h else acrossBound h) =
      alongBound h + (G.card-1) * acrossBound h := by
  rw [← add_sum_erase G _ ha,ite_eq_left rfl]
  apply congrArg (alongBound h + ·)
  calc
    _ = ∑ _b ∈ G.erase a, acrossBound h := by
      apply sum_congr rfl
      intro b hb
      exact ite_eq_right (Ne.symm (mem_erase.mp hb).1)
    _ = _ := by simp [card_erase_of_mem ha]

theorem separated_layers (hF : ¬round F) (hr : 0 < r) (hh : 0 < h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) (hs : separated G h) :
    (edges ((G * roots h).image F) r).card ≤
      G.card * (alongBound h + (G.card-1)*acrossBound h) := by
  have hsub : edges ((G * roots h).image F) r ⊆ (G ×ˢ G).biUnion (layerImage F h r) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,_,he⟩ := mem_edges.mp hp
    change x ∈ _ at hx
    change y ∈ _ at hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,z,hz,rfl⟩ := mem_mul.mp hs
    obtain ⟨b,hb,w,hw,rfl⟩ := mem_mul.mp ht
    exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_image.mpr
      ⟨(z,w),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,he⟩,rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ q ∈ G ×ˢ G, if q.1=q.2 then alongBound h else acrossBound h := by
      apply sum_le_sum
      intro q hq
      obtain ⟨ha,hb⟩ := mem_product.mp hq
      exact card_image_le.trans (separated_layer hF hr hh (hu _ ha) (hu _ hb) (hs _ ha _ hb)
        (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
        (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2)
        (fun _ hp => (mem_filter.mp hp).2))
    _ = _ := by
      rw [sum_product]
      calc
        _ = ∑ _a ∈ G, (alongBound h + (G.card-1)*acrossBound h) := by
          apply sum_congr rfl
          intro a ha
          exact row_cost ha h
        _ = _ := by simp

end Chord

end Directions
