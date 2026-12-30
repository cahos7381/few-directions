/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleHidden

/-!
# Bounding the collinearity of points with small pencils
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {D' : Finset ℝ} {r s : ℝ} {Q : Finset ℂ}

def duet (Y : Finset ℂ) (x y : ℂ) :=
  ((fellow Y x y).erase y).image fun z => (y,z)

def rim (Y : Finset ℂ) (s r : ℝ) (x : ℂ) :=
  (stacked Y x).filter fun y => level s y ≠ r

def duets (Y : Finset ℂ) (s r : ℝ) (x : ℂ) :=
  (rim Y s r x).biUnion (duet Y x)

theorem Cross.duets_size (h : Cross X Y D') (hx : x ∈ X)
    (hn : 0 < Y.card) (hy : LineBound Y (Y.card/100)) (hf : x ∉ visible X Y) :
    100*Y.card ≤ (duets Y s r x).card := by
  let U := (stacked Y x).filter fun y => ¬level s y ≠ r
  have hu : U.card ≤ Y.card/100 := by
    apply (hy.mono ((filter_subset ..).trans (filter_subset ..))).line_card
      (a:=s) (b:=-1) (c:=r) (Or.inr (by norm_num))
    intro y hy'
    have he : level s y = r := not_not.mp (mem_filter.mp hy').2
    unfold level at he
    linarith
  have hr : (rim Y s r x).card+U.card = (stacked Y x).card := card_filter_add_card_filter_not ..
  have hs := h.many hx hn hy hf
  have hd : (rim Y s r x : Set ℂ).PairwiseDisjoint (duet Y x) := by
    intro y _ z _ hyz
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    obtain ⟨v,_,hv⟩ := mem_image.mp he'
    exact hyz (Prod.mk.inj hv).1.symm
  have ht : ∀ y ∈ rim Y s r x, 1000 ≤ (duet Y x y).card := by
    intro y hy'
    obtain ⟨hy',hh⟩ := mem_filter.mp (mem_filter.mp hy').1
    have he : y ∈ fellow Y x y := mem_filter.mpr ⟨hy',rfl⟩
    rw [duet,card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2),card_erase_of_mem he]
    omega
  rw [duets,card_biUnion hd]
  refine le_trans ?_ (sum_le_sum ht)
  rw [sum_const,smul_eq_mul]
  omega

theorem duets_data (he : (y,z) ∈ duets Y s r x) :
    y ∈ Y ∧ z ∈ Y ∧ y ≠ z ∧ level s y ≠ r ∧ slope x z = slope x y := by
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp he
  obtain ⟨v,hv,hh⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hh⟩ := mem_filter.mp hv
  exact ⟨(mem_filter.mp hu).1,hv,hv'.symm,hu',hh⟩

theorem Cross.duets_hit (h : Cross X Y D') (hc : Rank.Projection.Clean Y)
    (hx : x ∈ X) (he : (y,z) ∈ duets Y s r x) :
    level (slope y z) x = level (slope y z) y := by
  obtain ⟨hy,hz,hyz,_,hs⟩ := duets_data he
  have h₁ := (chord_level (h _ hx _ hy).1).mp (Eq.refl (slope x y))
  have h₂ := (chord_level (h _ hx _ hz).1).mp hs
  rwa [(chord_level (hc.re_ne hy hz hyz)).mpr (h₁.symm.trans h₂)]

theorem Cross.bad_cap (h : Cross X Y D') (hc : Rank.Projection.Clean X)
    (hc' : Rank.Projection.Clean Y) (hn : 2 ≤ Y.card) (hy : LineBound Y (Y.card/100)) :
    LineBound (X \ visible X Y) (Y.card/100) := by
  intro Q hq hcol
  have hn' : 0 < Y.card := by omega
  rcases le_or_gt Q.card 1 with he|he
  · rcases Q.eq_empty_or_nonempty with ht|⟨v,hv⟩
    · simp [ht]
    obtain ⟨hx,hf⟩ := mem_sdiff.mp (hq hv)
    have his := h.pencil_min hx hn' hy
    have h₂ : (pencil Y v).card < max 2 (Y.card/1000000) :=
      lt_of_not_ge fun h' => hf (mem_filter.mpr ⟨hx,h'⟩)
    omega
  obtain ⟨p,hp,q,hq',hpq⟩ := one_lt_card.mp he
  have hs : Q ⊆ X := hq.trans sdiff_subset
  let d := slope p q
  let l := level d p
  have hl : ∀ v ∈ Q, level d v = l :=
    level_line ⟨hc.sep.mono (coe_subset.mpr hs)⟩ hcol hp hq' hpq
  have hd : (Q : Set ℂ).PairwiseDisjoint (duets Y d l) := by
    intro x hx u hu hxu
    apply disjoint_left.mpr
    rintro ⟨y,z⟩ he he'
    have h₁ := h.duets_hit hc' (hs hx) he
    have h₂ := h.duets_hit hc' (hs hu) he'
    have ht : slope y z = d := ((chord_level (hc.re_ne (hs hx) (hs hu) hxu)).mpr
      (h₁.trans h₂.symm)).symm.trans ((chord_level (hc.re_ne (hs hx) (hs hu) hxu)).mpr
      ((hl _ hx).trans (hl _ hu).symm))
    rw [ht] at h₁
    exact (duets_data he).2.2.2.1 (h₁.symm.trans (hl _ hx))
  have hu : Q.biUnion (duets Y d l) ⊆ Y ×ˢ Y := by
    apply biUnion_subset.mpr
    rintro x _ ⟨y,z⟩ he
    obtain ⟨hy,hz,_⟩ := duets_data he
    exact mem_product.mpr ⟨hy,hz⟩
  have hh : ∀ x ∈ Q, 100*Y.card ≤ (duets Y d l x).card := by
    intro x hx
    exact h.duets_size (hs hx) hn' hy (mem_sdiff.mp (hq hx)).2
  have h₄ := card_le_card hu
  rw [card_product,card_biUnion hd] at h₄
  have h₅ := (sum_le_sum hh).trans h₄
  rw [sum_const,smul_eq_mul,←mul_assoc] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ hn'
  omega

end Directions.BandGap.Lift.Angles
