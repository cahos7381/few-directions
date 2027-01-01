/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoMagnitude

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def ratios (A B : Finset ℝ) : Finset ℝ := (A ×ˢ B).image fun p => p.1/p.2

theorem mem_ratios : t∈ratios A B ↔ ∃ x∈A, ∃ y∈B, x/y=t := by
  constructor
  · intro ht
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    exact ⟨_,hx,_,hy,rfl⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

structure Proper (A B : Finset ℝ) : Prop where
  nz : NZ A
  nz' : NZ B
  num : 2≤A.card
  den : 2≤B.card

def quota (A B : Finset ℝ) (k : ℕ) : Prop := (ratios A B).card+2≤A.card+B.card+k

namespace Proper

theorem nonempty (h : Proper A B) : A.Nonempty := card_pos.mp (Nat.lt_of_succ_le
  (Nat.le_trans (by decide) h.num))
theorem nonempty' (h : Proper A B) : B.Nonempty := card_pos.mp (Nat.lt_of_succ_le
  (Nat.le_trans (by decide) h.den))

theorem signed (h : Proper A B) : Signed A B (ratios A B) :=
  ⟨h.nonempty,h.nonempty',h.nz,h.nz',fun x hx y hy => mem_ratios.mpr ⟨x,hx,y,hy,rfl⟩⟩

theorem ratios_nz (h : Proper A B) : NZ (ratios A B) := by
  intro ht
  obtain ⟨_,hx,_,hy,he⟩ := mem_ratios.mp ht
  exact div_ne_zero (h.nz.ne hx) (h.nz'.ne hy) he

theorem alternatives (h : Proper A B) (hk : k≤1) (he : Even (A.card+B.card+k))
    (hd : quota A B k) :
    (k=1 ∧ ¬paired A ∧ ¬paired B) ∨ (paired A ∧ paired B ∧ gap A+gap B=k) :=
  h.signed.alternatives h.num h.den hk he hd

theorem closed (_h : Proper A B) (hk : gap A+gap B≤1) :
    gap (ratios A B)=0 := by
  apply gap_zero.mpr
  refine Subset.antisymm ?_ (sub_reflect _)
  intro t ht
  rcases mem_reflect.mp ht with ht|ht
  · exact ht
  obtain ⟨x,hx,y,hy,he⟩ := mem_ratios.mp ht
  by_cases ha : gap A=0
  · have hn : -x∈A := (gap_zero.mp ha) ▸ reflect_neg (sub_reflect A hx)
    exact mem_ratios.mpr ⟨_,hn,_,hy,by rw [neg_div,he,neg_neg]⟩
  have hb := gap_zero.mp (show gap B=0 by omega)
  have hn : -y∈B := hb ▸ reflect_neg (sub_reflect B hy)
  exact mem_ratios.mpr ⟨_,hx,_,hn,by rw [div_neg,he,neg_neg]⟩

theorem saturated (h : Proper A B) (hk : k≤1) (he : Even (A.card+B.card+k))
    (hd : quota A B k) :
    Saturated (magnitudes A) (magnitudes B) (magnitudes (ratios A B)) := by
  have hh := h.signed.abs_ratios
  refine ⟨hh,le_antisymm ?_ hh.card⟩
  rcases h.alternatives hk he hd with ⟨_,ha,hb⟩|⟨_,_,hg⟩
  · rw [mag_single ha,mag_single hb]
    have hs : (magnitudes (ratios A B)).card≤(ratios A B).card := card_image_le
    unfold quota at hd
    omega
  have := h.nz.mag_count
  have := h.nz'.mag_count
  have hm := h.ratios_nz.mag_count
  rw [h.closed (by omega)] at hm
  unfold quota at hd
  omega

theorem mag_geometric (h : Proper A B) (hk : k≤1) (he : Even (A.card+B.card+k))
    (hd : quota A B k) :
    (magnitudes A).card=1 ∨ (magnitudes B).card=1 ∨
    ∃ q, Geometric (magnitudes A) q ∧ Geometric (magnitudes B) q := by
  have hs := h.saturated hk he hd
  have hA := card_pos.mpr hs.num
  have hB := card_pos.mpr hs.den
  by_cases ha : (magnitudes A).card=1
  · exact Or.inl ha
  by_cases hb : (magnitudes B).card=1
  · exact Or.inr (Or.inl hb)
  have hf := hs.grow_den (by omega)
  exact Or.inr (Or.inr ⟨_,hs.grow_num (by omega) hf,hf⟩)

end Proper

end TwoLine


end Directions.Critical
