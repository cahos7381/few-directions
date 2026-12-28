module

public import Directions.NearMinimum.ExtraRowsArrange

/-!
# Covering the records by one palette per rotation and half the outer pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ManyRim

open Views Views.Spread Observers LinearBound CompleteViews RimRows
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d h g l : ℕ}
    {V Z : Finset (ℂ × ℂ)} {e e' : ℂ × ℂ}

def palette (U : Finset ℂ) (h : ℕ) (v : ℂ) :=
  (U ×ˢ poly h).image fun e => bundle e.1 v e.2

def excess (V : Finset (ℂ × ℂ)) (P : Finset ℂ) (h : ℕ) (v : ℂ) :=
  (V ×ˢ (P \ poly h)).image fun e => ink (row v e.1) e.2

theorem size_union (U : Finset ℂ) (V : Finset (ℂ × ℂ)) (hp : Built P h t)
    (hh : 0<h) (v : ℂ) :
    (palette U h v ∪ excess V P h v).card ≤ U.card*h + t*(2*V.card) := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    rw [card_product,card_roots hh]
  apply card_image_le.trans
  have h₁ := card_sdiff_add_card_eq_card hp.sub
  rw [hp.size,card_roots hh] at h₁
  rw [card_product,show (P \ Directions.roots h).card=2*t by omega]
  exact le_of_eq (by ring)

theorem flip_ink (e : ℂ × ℂ) (p v : ℂ) :
    ink (row v (flip e)) p = ink (row v e) (-p) := by
  simp only [row,flip,ink,mul_neg,Filling.neg_fan]

namespace Family
variable (fr : Family h U V v x)
include fr

theorem paint (hp : Built P h t) (he : Even h) (hf : e ∈ mirror V) (hz : z ∈ P)
    (hn : z ∉ (row v e).pts) :
    ink (row v e) z ∈ palette U h v ∪ excess V P h v := by
  by_cases ha : z ∈ poly h
  · rw [read_product fr.pos (fr.proper e hf) ha hn (u:=e.1) (v:=v) rfl rfl]
    exact mem_union_left _ (mem_image.mpr ⟨(e.1,e.2*z),
      mem_product.mpr ⟨fr.labels e hf,mul_mem_roots fr.pos (fr.proper e hf).1 ha⟩,rfl⟩)
  apply mem_union_right
  rcases mem_union.mp hf with h₁|h₁
  · exact mem_image.mpr ⟨(e,z),mem_product.mpr ⟨h₁,mem_sdiff.mpr ⟨hz,ha⟩⟩,rfl⟩
  obtain ⟨a,ha',rfl⟩ := mem_image.mp h₁
  have hb : -z ∉ poly h := by
    rw [mem_roots fr.pos,he.neg_pow]
    exact mt (mem_roots fr.pos).mpr ha
  exact mem_image.mpr ⟨(a,-z),mem_product.mpr ⟨ha',mem_sdiff.mpr ⟨hp.symm _ hz,hb⟩⟩,
    (flip_ink a z v).symm⟩

end Family

end ManyRim

end Directions
