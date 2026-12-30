module

public import Lift30.Background.Orders.RayEnergy

/-!
# Excluding the polygon directions before counting observations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

open LinearBound

def free (P : Finset ℂ) (h : ℕ) := codes P \ layer h (-1)

def poles (P : Finset ℂ) := P.filter fun z => z ≠ 0 ∧ ‖z‖ ≠ 1

theorem pole {z} (hz : z ∈ poles P) : z ∈ P ∧ z ≠ 0 ∧ ‖z‖ ≠ 1 :=
  mem_filter.mp hz

theorem avoids (ha : A ⊆ roots h) (hh : 0 < h) (hp : p ∈ poles P) : p ∉ A :=
  fun e => (pole hp).2.2 (roots_unit hh (ha e))

theorem old (ha : A ⊆ roots h) (hh : 0 < h) : codes A ⊆ layer h (-1) := by
  intro z hz
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hz
  rw [code_chord (roots_unit hh (ha hx)) (roots_unit hh (ha hy)) hn]
  exact mem_image.mpr ⟨_,mul_mem_roots hh (ha hx) (ha hy),neg_one_mul _⟩

theorem unused (hg : General P) (hs : A ⊆ P) (ha : A ⊆ roots h) (hh : 0 < h)
    (hv : 3 ≤ A.card) :
    (free P h).card + A.card ≤ (lines P).card := by
  have ht : codes A ⊆ codes P ∩ layer h (-1) := subset_inter (codes_mono hs) (old ha hh)
  have hl := Jet.lower (hg.mono hs) hv
  rw [card_lines] at hl ⊢
  exact (Nat.add_le_add_left (hl.trans (card_le_card ht)) _).trans_eq
    (card_sdiff_add_card_inter (codes P) (layer h (-1)))

theorem visible (hs : A ⊆ P) (ha : A ⊆ roots h) (hh : 0 < h) (hp : p ∈ poles P) :
    outside h A p ⊆ free P h := by
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_sdiff.mpr ⟨code_sub_mem (hs hx) (pole hp).1
    (fun e => avoids ha hh hp (e ▸ hx)),hn⟩

theorem upper (h : ℕ) (p : ℂ) : (outside h A p).card ≤ A.card :=
  (card_le_card sdiff_subset).trans card_image_le

theorem dark (hh : 0 < h) (ha : A ⊆ roots h) (hp : p ∈ poles P) :
    A.card - 18 ≤ (outside h A p).card :=
  Nat.sub_le_iff_le_add.mpr (outside_lower hh ha (pole hp).2.1 (pole hp).2.2)

theorem meet (ha : A ⊆ roots h) (hh : 0 < h) (hp : p ∈ poles P)
    (hq : q ∈ poles P) (hd : p^2 ≠ q^2) :
    let k := (outside h A p ∩ outside h A q).card
    k ≤ 54 ∧ (Odd h → k ≤ 12) ∧ (¬4 ∣ h → k ≤ 48) := by
  have hl := card_le_card (inter_subset_inter
    (show outside h A p ⊆ A.image (fan p) from sdiff_subset)
    (show outside h A q ⊆ A.image (fan q) from sdiff_subset))
  obtain ⟨hb,ho,ht⟩ := direction_orbit_roots hh ha ha (pole hp).2.1 (pole hp).2.2
    (pole hq).2.1 (pole hq).2.2 hd
  exact ⟨hl.trans hb,fun e => hl.trans (ho e),fun e => hl.trans (ht e)⟩

end Ray

end Directions
