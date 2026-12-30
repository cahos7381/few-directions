/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleObscured

/-!
# The geometric mean estimate for cross directions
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

/-- A line contains at least three quarters of the first bank and all
of the second. -/
def Dominant (X Y : Finset ℂ) (D' : Finset ℝ) :=
  ∃ s ∈ D', ∃ r, (∀ y ∈ Y, level s y = r) ∧
    3*X.card ≤ 4*(X.filter fun x => level s x = r).card

theorem SingleChord.dominant (h : SingleChord X Y D') : Dominant X Y D' := by
  obtain ⟨s,hs,r,hr⟩ := h
  refine ⟨s,hs,r,fun _ hy => hr _ (mem_union_right _ hy),?_⟩
  rw [filter_true_of_mem (fun _ hx => hr _ (mem_union_left _ hx))]
  omega

theorem Cross.inj_pencil (h : Cross X Y D') (hc : Rank.Projection.Clean Y)
    (hx : x ∈ X) (hq : Q ⊆ Y) (hl : ∀ p ∈ Q, level s p = r) (hn : level s x ≠ r) :
    Q.card ≤ (pencil Y x).card := by
  apply card_le_card_of_injOn (slope x)
  · exact fun _ hy => pencil_contains (hq hy) x
  intro y hy z hz he
  by_contra hne
  have h₁ := (chord_level (h _ hx _ (hq hy)).1).mp he
  have h₂ := (chord_level (h _ hx _ (hq hz)).1).mp (Eq.refl (slope x z))
  have hu := hc.re_ne (hq hy) (hq hz) hne
  have ht : slope x z = s := ((chord_level hu).mpr (h₁.symm.trans h₂)).symm.trans
    ((chord_level hu).mpr ((hl _ hy).trans (hl _ hz).symm))
  rw [ht] at h₁
  exact hn (h₁.trans (hl _ hy))

theorem Cross.giant (h : Cross X Y D') (hc : Rank.Projection.Clean X)
    (hc' : Rank.Projection.Clean Y) (hy : 2 ≤ Y.card) (hn : Y.card ≤ X.card)
    (hv : 4*(visible X Y).card < X.card) (hl : ¬LineBound Y (Y.card/100)) :
    X.card*Y.card ≤ crossCost*D'.card^2 ∨ Dominant X Y D' := by
  unfold LineBound at hl
  push Not at hl
  obtain ⟨Q,hq,hcol,hq'⟩ := hl
  obtain ⟨Q,hq,hcol,hq'⟩ : ∃ Q ⊆ Y, Collinear ℝ (Q : Set ℂ) ∧ threshold Y ≤ Q.card := by
    rcases le_or_gt 2 Q.card with he|he
    · exact ⟨Q,hq,hcol,by unfold threshold;omega⟩
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hy
    exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),by simpa using collinear_pair ℝ a b,by
      rw [card_pair hab];unfold threshold;omega⟩
  have h₂ : 1 < Q.card := lt_of_lt_of_le (by unfold threshold;omega) hq'
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h₂
  let d := slope a b
  let l := level d a
  have he : ∀ p ∈ Q, level d p = l :=
    level_line ⟨hc'.sep.mono (coe_subset.mpr hq)⟩ hcol ha hb hab
  let A := X.filter fun x => level d x = l
  have hs : X \ visible X Y ⊆ A := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    by_contra he'
    exact hh (mem_filter.mpr ⟨hx,hq'.trans (h.inj_pencil hc' hx hq he he')⟩)
  have hh := card_le_card hs
  rw [card_sdiff_of_subset (show visible X Y ⊆ X from filter_subset ..)] at hh
  by_cases h' : ∀ y ∈ Y, level d y = l
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := h _ hx _ (hq ha)
    rw [(chord_level h₁).mpr hx'] at h₂
    exact Or.inr ⟨d,h₂,l,h',by change 3*X.card ≤ 4*A.card;omega⟩
  push Not at h'
  obtain ⟨y,hy,hy'⟩ := h'
  have ha := h.flip.inj_pencil hc hy (show A ⊆ X from filter_subset ..)
    (fun _ h => (mem_filter.mp h).2) hy'
  have hp : pencil X y ⊆ D' := by
    intro s hs'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs'
    exact (h.flip _ hy _ hz).2
  have he := ha.trans (card_le_card hp)
  have hb : X.card ≤ 2*D'.card := by omega
  left
  calc
    _ ≤ (2*D'.card)*(2*D'.card) := Nat.mul_le_mul hb (hn.trans hb)
    _ = 4*D'.card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem Cross.power (h : Cross X Y D') (hc : Rank.Projection.Clean X)
    (hc' : Rank.Projection.Clean Y) (hy : 2 ≤ Y.card) (hn : Y.card ≤ X.card) :
    X.card*Y.card ≤ crossCost*D'.card^2 ∨ Dominant X Y D' := by
  rcases le_or_gt X.card (4*(visible X Y).card) with hv|hv
  · exact Or.inl (h.rich_visible (by omega) hn hv)
  by_cases hl : LineBound Y (Y.card/100)
  swap
  · exact h.giant hc hc' hy hn hv hl
  have hh := h.stack_bound (by omega) hl (Subset.refl _) (h.bad_cap hc hc' hy hl)
  rw [card_sdiff_of_subset (show visible X Y ⊆ X from filter_subset ..)] at hh
  rcases h.bound hc hc' with h'|h'
  swap
  · exact Or.inr h'.dominant
  rw [min_eq_right hn] at h'
  left
  calc
    _ ≤ (40000*D'.card)*(20000*D'.card) := Nat.mul_le_mul (by omega) h'
    _ = 800000000*D'.card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Directions.BandGap.Lift.Angles
