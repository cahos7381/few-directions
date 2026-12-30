/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePencils

/-!
# Few directions to a set with no large line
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

def fellow (Y : Finset ℂ) (x y : ℂ) := Y.filter fun z => slope x z = slope x y

def stacked (Y : Finset ℂ) (x : ℂ) :=
  Y.filter fun y => 100000 ≤ (fellow Y x y).card

theorem pencil_contains (hy : y ∈ Y) (x : ℂ) : slope x y ∈ pencil Y x :=
  mem_image_of_mem _ hy

theorem Cross.pencil_min (h : Cross X Y D') (hx : x ∈ X)
    (hn : 0 < Y.card) (hy : LineBound Y (Y.card/100)) :
    2 ≤ (pencil Y x).card := by
  by_contra! he
  obtain ⟨y,hy'⟩ := card_pos.mp hn
  let t := slope x y
  have h₁ : Y.card ≤ Y.card/100 := by
    apply hy.line_card (a:=t) (b:=-1) (c:=level t x) (Or.inr (by norm_num))
    intro z hz
    have h₂ : slope x z = t := card_le_one.mp (by omega) _ (pencil_contains hz x)
      _ (pencil_contains hy' x)
    have ht := (chord_level (h _ hx _ hz).1).mp h₂
    unfold level at *
    linarith
  omega

theorem Cross.many (h : Cross X Y D') (hx : x ∈ X)
    (hn : 0 < Y.card) (hy : LineBound Y (Y.card/100)) (hf : x ∉ visible X Y) :
    9*Y.card ≤ 10*(stacked Y x).card := by
  have h₁ := h.pencil_min hx hn hy
  have h₂ : (pencil Y x).card < max 2 (Y.card/1000000) :=
    lt_of_not_ge fun h' => hf (mem_filter.mpr ⟨hx,h'⟩)
  let S := Y.filter fun y => ¬100000 ≤ (fellow Y x y).card
  have hs : S.card ≤ 100000*(pencil Y x).card := by
    apply card_le_mul_card_image_of_maps_to (f:=slope x)
    · exact fun _ hy' => pencil_contains (mem_filter.mp hy').1 x
    intro t _
    let F := S.filter fun y => slope x y = t
    change F.card ≤ 100000
    rcases F.eq_empty_or_nonempty with hh|⟨y,hy'⟩
    · simp [hh]
    obtain ⟨hy',he⟩ := mem_filter.mp hy'
    apply (card_le_card (show F ⊆ fellow Y x y from ?_)).trans (le_of_not_ge (mem_filter.mp hy').2)
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,hz'.trans he.symm⟩
  have ho : (stacked Y x).card + S.card = Y.card := card_filter_add_card_filter_not ..
  omega

theorem Cross.stacked_pair (h : Cross X Y D') (hx : x ∈ X)
    (hy : y ∈ stacked Y x) (hs : x ∈ Q) :
    (x,y) ∈ Rich.richPairs (Q ∪ Y) 100000 := by
  obtain ⟨hy,ht⟩ := mem_filter.mp hy
  have he := (h _ hx _ hy).1
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_union_left _ hs,mem_union_right _ hy,
    ne_of_apply_ne _ he⟩,ht.trans (card_le_card ?_)⟩
  intro z hz
  obtain ⟨hz,h₁⟩ := mem_filter.mp hz
  have h₂ := (h _ hx _ hz).1
  have hw {v : ℂ} (hu : x.re ≠ v.re) : wrap (slope x v) = code (v-x) := by
    rcases lt_or_gt_of_ne hu with hu|hu
    · exact slope_code hu
    rw [slope_symm,code_sub_swap]
    exact slope_code hu
  refine mem_filter.mpr ⟨mem_union_right _ hz,
    (collinear_iff_code (ne_of_apply_ne _ he) (ne_of_apply_ne _ h₂)).mpr ?_⟩
  rw [←hw he,←hw h₂,h₁]

theorem Cross.stack_bound (h : Cross X Y D') (hn : 0 < Y.card)
    (hy : LineBound Y (Y.card/100))
    (hq : Q ⊆ X \ visible X Y) (hl : LineBound Q (Y.card/100)) :
    Q.card < Y.card := by
  by_contra! he
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq he
  let U := fun x : ℂ => (stacked Y x).image (fun y => (x,y))
  have h₁ : W.biUnion U ⊆ Rich.richPairs (W ∪ Y) 100000 := by
    apply biUnion_subset.mpr
    intro x hx e he'
    obtain ⟨y,hy',rfl⟩ := mem_image.mp he'
    exact h.stacked_pair (mem_sdiff.mp (hq (hw hx))).1 hy' hx
  have h₂ : (W : Set ℂ).PairwiseDisjoint U := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro e hx hy'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hy'
    exact hxy (Prod.mk.inj hv).1.symm
  have h₃ : 9*Y.card^2 ≤ 10*(W.biUnion U).card := by
    rw [card_biUnion h₂,mul_sum]
    have h₄ : ∀ x ∈ W, 9*Y.card ≤ 10*(U x).card := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp (hq (hw hx))
      unfold U
      rw [card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2)]
      exact h.many hx₁ hn hy hx₂
    exact le_trans (le_of_eq (by rw [sum_const,smul_eq_mul,hw'];ring)) (sum_le_sum h₄)
  have h₅ := (Nat.mul_le_mul_left 100000 (card_le_card h₁)).trans
    (Rich.richPairs_size (cross_cap (hl.mono hw) hy) (by decide))
  have h₆ : (W ∪ Y).card ≤ 2*Y.card := (card_union_le ..).trans (by omega)
  have h₇ : 100000*(W.biUnion U).card ≤
      9*100000*(2*(Y.card/100))*(2*Y.card) + 1152*(2*Y.card)^2 := h₅.trans (by gcongr)
  have h₈ := Nat.mul_le_mul_right Y.card (show 100*(Y.card/100) ≤ Y.card by omega)
  nlinarith only [h₃,h₇,h₈,sq_pos_of_pos hn]

end Directions.BandGap.Lift.Angles
