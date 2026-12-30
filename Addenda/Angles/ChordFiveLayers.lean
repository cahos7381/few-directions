module

public import Addenda.Angles.ChordFiveProduct

/-!
# Many arbitrary phases with a diagonal improvement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Five

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

theorem layer (hl : Limit k) (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ if a=b then 2*k else 16 := by
  split
  · subst b
    exact along hl hF hr ho ha hx hy he
  next heq =>
    simpa only [ite_eq_right_iff.mpr (fun h => (heq h).elim)] using
      odd_layer hF hr ho ha hb hx hy he

theorem image_limit (hl : Limit k) (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    {q : ℂ × ℂ} (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ = 1) :
    (layerImage F h r q).card ≤ if q.1=q.2 then 2*k else 16 :=
  card_image_le.trans (layer hl hF hr ho ha hb
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2)
    (fun _ hp => (mem_filter.mp hp).2))

theorem many (hl : Limit k) (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (hu : ∀ u ∈ G, ‖u‖ = 1) :
    (edges ((G * roots h).image F) r).card + 16*G.card ≤ G.card * G.card * 16 + 2*k*G.card := by
  have hs : edges ((G * roots h).image F) r ⊆ (G ×ˢ G).biUnion (layerImage F h r) := by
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
  have hd := (card_le_card hs).trans card_biUnion_le
  have hk : (edges ((G * roots h).image F) r).card ≤
      ∑ q ∈ G ×ˢ G, (if q.1=q.2 then 2*k else 16) :=
    hd.trans (sum_le_sum (fun q hq =>
      image_limit hl hF hr ho (hu _ (mem_product.mp hq).1) (hu _ (mem_product.mp hq).2)))
  have he : ∑ q ∈ G ×ˢ G, (if q.1=q.2 then 16 else 0) = 16 * G.card := by
    rw [sum_product]
    simp only [sum_ite_eq]
    simp [mul_comm]
  have he' : ∑ q ∈ G ×ˢ G, (if q.1=q.2 then 2*k else 0) = 2*k * G.card := by
    rw [sum_product]
    simp only [sum_ite_eq]
    simp [mul_comm]
  rw [← he,← he']
  apply (Nat.add_le_add_right hk _).trans
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ q ∈ G ×ˢ G, (16 + if q.1=q.2 then 2*k else 0) := by
      apply sum_le_sum
      intro q _
      split <;> omega
    _ = _ := by simp [sum_add_distrib]

end Chord.Five

end Directions
