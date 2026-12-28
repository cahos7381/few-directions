module

public import Directions.Occupancy.GridFans
public import Directions.Occupancy.PolarBound

/-!
# Two off-centre points must be opposite once 3800 points occupy a root layer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid DoubleFan Chord

variable {P A : Finset ℂ} {p q : ℂ} {h : ℕ}

theorem fresh_lower (hg : General P) (hs : A ⊆ P) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hn : ‖p‖ ≠ 1) (hh : 0 < h) (ha : OneLayer A h) :
    A.card ≤ (fresh A p).card+18 := by
  have hpa : p ∉ A := fun he => hn (roots_unit hh (ha.sub he))
  let T := A.image (fan p)
  have ht : T.card = A.card := card_image_of_injOn (hg.fan_injective hp hs hpa)
  let B := (roots h).filter fun x => partner p x ∈ roots h
  have hB : T ∩ codes A ⊆ B.image (fan p) := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rw [ha.dirs] at hm
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha.sub hx,partner_mem hh (ha.sub hx) hm⟩ : x ∈ B)
  have hu := ((card_le_card hB).trans card_image_le).trans (Polar.all_bound hh hp0 hn)
  have : (T \ codes A).card + (T ∩ codes A).card = T.card := card_sdiff_add_card_inter .. 
  change A.card ≤ (T \ codes A).card + 18
  omega

theorem opposite (hg : General P) (hs : A ⊆ P) (hp : p ∈ P) (hq : q ∈ P)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1)
    (hh : 0 < h) (ha : OneLayer A h) (hn : (3800 ≤ A.card ∧ 10*(codes P).card ≤ 21*A.card) ∨
      (5300 ≤ A.card ∧ 1000*(codes P).card ≤ 2174*A.card)) :
    p = q ∨ p = -q := by
  by_contra! he
  have h₁ := fresh_lower hg hs hp hp0 hp' hh ha
  have h₂ := fresh_lower hg hs hq hq0 hq' hh ha
  have hu := card_le_card (union_subset
    (fresh_subset hs hp (fun h => hp' (roots_unit hh (ha.sub h))))
    (fresh_subset hs hq (fun h => hq' (roots_unit hh (ha.sub h)))))
  have hv := card_sdiff_add_card_eq_card (codes_mono hs)
  rw [ha.card hh] at hv
  have hi := card_union_add_card_inter (fresh A p) (fresh A q)
  obtain ⟨x,y,hxy⟩ := fresh_matches (fun _ ht => roots_unit hh (ha.sub ht)) p q
  have ht := overlap hh (by decide : 0 < 13) ha.sub hxy hp0 hq0 hp' hq' he.1 he.2
  have := ha.size hh
  omega

end Strips

end Directions
