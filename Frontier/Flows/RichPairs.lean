/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftRich
public import Lift30.Incidence.CapConic

/-!
# Uniform tail bound for pairs carried by rich lines
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Complex _root_.Directions.ST

/-- Number of points on the line, including both endpoints when present. -/
def occupancy (P : Finset ℂ) (x y : ℂ) : ℕ :=
  (P.filter fun z => Collinear ℝ ({x,y,z} : Set ℂ)).card

def richPairs (P : Finset ℂ) (k : ℕ) :=
  P.offDiag.filter fun e => k ≤ occupancy P e.1 e.2

theorem occupancy_link (P : Finset ℂ) (he : x.re ≠ y.re) :
    occupancy P x y ≤ (link P x y).card := by
  have hxy : x ≠ y := ne_of_apply_ne _ he
  apply card_le_card
  intro z hz
  obtain ⟨hz,hcol⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,?_⟩
  by_cases hx : x = z
  · rw [← hx]
    exact through_left ..
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr (Ne.symm hx))).mp
    ((collinear_iff_code hxy hx).mp hcol)
  have h₁ := congrArg Complex.re hr
  have h₂ := congrArg Complex.im hr
  simp only [smul_re,smul_im,sub_re,sub_im,smul_eq_mul] at h₁ h₂
  have ht := through_right he
  have ht' := through_left x y
  have hn : r ≠ 0 := fun hh => hxy.symm (sub_eq_zero.mp (hr.symm.trans (by rw [hh,zero_smul])))
  unfold Hit ST.val at *
  apply (mul_right_inj' hn).mp
  linear_combination ht - ht' + r * ht' + (through x y).re * h₁ - h₂

theorem link_size (hb : LineBound P B) (x y : ℂ) : (link P x y).card ≤ B := by
  let l := through x y
  apply (hb.mono (filter_subset (Hit l) P)).line_card
    (a := l.re) (b := -1) (c := -l.im) (Or.inr (by norm_num))
  intro z hz
  have h : l.re*z.re-l.im = z.im := (mem_filter.mp hz).2
  linear_combination h

def vertical (P : Finset ℂ) := (P ×ˢ P).filter fun e => e.1.re = e.2.re

theorem vertical_size (hb : LineBound P B) : (vertical P).card ≤ B*P.card := by
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst)
  · exact fun e h => (mem_product.mp (mem_filter.mp h).1).1
  intro x hx
  let Z := (vertical P).filter fun e => e.1 = x
  have hi : Set.InjOn Prod.snd (↑Z : Set (ℂ × ℂ)) := by
    intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  change Z.card ≤ B
  rw [← card_image_of_injOn hi]
  have hs : Z.image Prod.snd ⊆ P := by
    rintro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1).2
  apply (hb.mono hs).line_card (a:=1) (b:=0) (c:=-x.re) (Or.inl one_ne_zero)
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  have heq : e.1 = x := (mem_filter.mp he).2
  have hh : e.1.re = e.2.re := (mem_filter.mp (mem_filter.mp he).1).2
  simp [← heq,hh]

theorem richPairs_size (hb : LineBound P B) (hk : 0 < K) :
    K*(richPairs P K).card ≤ 9*K*B*P.card + 1152*P.card^2 := by
  have hs : richPairs P K ⊆ crowded P K B ∪ vertical P := by
    rintro ⟨x,y⟩ h
    obtain ⟨he,ho⟩ := mem_filter.mp h
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
    have hp : (x,y) ∈ P ×ˢ P := mem_product.mpr ⟨hx,hy⟩
    by_cases hxy : x.re = y.re
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hxy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hxy,ho.trans (occupancy_link P hxy),link_size hb _ _⟩)
  have hu := Nat.mul_le_mul_left K ((card_le_card hs).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (vertical_size hb) _)))
  linarith only [hu,crowded_size P hk B]

theorem mate_count (P : Finset ℂ) (he : x ≠ y) :
    (P.filter fun z => code (z-x) = code (y-x)).card ≤ occupancy P x y := by
  apply card_le_card
  intro z hz
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  have hx : x ≠ z := by
    rintro rfl
    exact (div_ne_zero (sub_ne_zero.mpr he.symm) (by simp only [map_ne_zero];exact sub_ne_zero.mpr he.symm))
      (show code (y-x) = 0 by rw [← hc,sub_self];simp [code])
  exact mem_filter.mpr ⟨hz,(collinear_iff_code he hx).mpr hc.symm⟩

end Directions.BandGap.Lift.Rich
