/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatBalance

/-!
# Common cuts with ties retained
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ : ℝ}

variable {p₀ : ℂ → ℝ}

def arm (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (p₀ : ℂ → ℝ) (y : ℂ) :=
  P.filter fun x => (x,y) ∈ E ∧ p₀ x < p₀ y

theorem arm_count (h : Narrow P E K z r₀)
    (hp : Plentiful P E (whole P) (2*s) e)
    (up : Bool) (hl : ∀ f ∈ E, Side up (time P e) (time P f) → p₀ f.1 < p₀ f.2) :
    2*s ≤ (arm P E p₀ e.2).card := by
  apply (hp up).le.trans
  apply card_le_card_of_injOn Prod.fst
  · intro f hf
    obtain ⟨hf,hy,_,ho⟩ := mem_filter.mp hf
    rw [←hy]
    exact mem_filter.mpr ⟨(mem_offDiag.mp (h.short f hf).1).1,hf,hl _ hf ho⟩
  exact fun _ hf _ hg hh => Prod.ext hh ((mem_filter.mp hf).2.1.trans
    (mem_filter.mp hg).2.1.symm)

theorem crosses_row (h : Narrow P E K z r₀) (he : e ∈ E) (hf : f ∈ E) :
    (time P e < time P f → tilt P (time P e) < slope f.1 f.2) ∧
    (time P f < time P e → slope f.1 f.2 < tilt P (time P e)) := by
  have h₁ := h.edge (mem_product.mp (endpoints _ he)).1 (mem_product.mp (endpoints _ he)).2
  have h₂ := h.edge (mem_product.mp (endpoints _ hf)).1 (mem_product.mp (endpoints _ hf)).2
  unfold time
  rw [h₁.tilt_eq]
  exact ⟨h₁.tick_lt h₂,h₂.tick_lt h₁⟩

theorem arms (h : Narrow P E K z r₀) (he : e ∈ E) (hp : Plentiful P E (whole P) (2*s) e) :
    2*s ≤ (arm P E (Angles.row P (time P e)) e.2).card ∧
    2*s ≤ (arm P E (-(Angles.row P (time P e))) e.2).card := by
  rcases h.signed with hl|hr
  · constructor
    · apply arm_count h hp true
      intro f hf ho
      obtain ⟨hx,hy⟩ := mem_product.mp (endpoints _ hf)
      exact (level_lt_right (hl _ hx _ hy)).1.mpr ((crosses_row h he hf).1 ho)
    apply arm_count h hp false
    intro f hf ho
    obtain ⟨hx,hy⟩ := mem_product.mp (endpoints _ hf)
    exact neg_lt_neg ((level_lt_right (hl _ hx _ hy)).2.mpr ((crosses_row h he hf).2 ho))
  constructor
  · apply arm_count h hp false
    intro f hf ho
    obtain ⟨hx,hy⟩ := mem_product.mp (endpoints _ hf)
    apply (level_lt_right (hr _ hx _ hy)).2.mpr
    rw [slope_symm]
    exact (crosses_row h he hf).2 ho
  apply arm_count h hp true
  intro f hf ho
  obtain ⟨hx,hy⟩ := mem_product.mp (endpoints _ hf)
  apply neg_lt_neg
  apply (level_lt_right (hr _ hx _ hy)).1.mpr
  rw [slope_symm]
  exact (crosses_row h he hf).1 ho

def past (X : Finset ℂ) (p₀ : ℂ → ℝ) (x : ℂ) := X.filter fun y => p₀ y ≤ p₀ x

def cuts (X : Finset ℂ) (p₀ : ℂ → ℝ) (s : ℕ) :=
  X.filter fun x => s ≤ (past X p₀ x).card

theorem cuts_large (hn : 2*s ≤ X.card) (p₀ : ℂ → ℝ) : s ≤ (cuts X p₀ s).card := by
  let U := X.filter fun x => ¬s ≤ (past X p₀ x).card
  have hu : U.card ≤ s := by
    rcases U.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,hx,hmax⟩ := exists_max_image U p₀ h
    exact (card_le_card (show U ⊆ past X p₀ x from fun y h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,hmax _ h⟩)).trans (lt_of_not_ge (mem_filter.mp hx).2).le
  have hh : (cuts X p₀ s).card + U.card=X.card := card_filter_add_card_filter_not _
  omega

theorem choose_cut (hp : 0 < P.card) (hn : P.card ≤ d*Y.card)
    (hs : P.card ≤ C*s) (ha : ∀ y ∈ Y, 2*s ≤ (arm P E p₀ y).card) :
    ∃ a : ℂ, ∃ V ⊆ Y, P.card ≤ C*d*V.card ∧
      ∀ y ∈ V, p₀ a < p₀ y ∧ s ≤ (past (arm P E p₀ y) p₀ a).card := by
  let f (y) := cuts (arm P E p₀ y) p₀ s
  obtain ⟨a,_,h⟩ := vote (A:=Y) (card_pos.mp hp) f
    (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) (fun y hy => cuts_large (ha y hy) _)
  let V := Y.filter fun y => a ∈ f y
  refine ⟨a,V,filter_subset _ _,?_,?_⟩
  · apply hn.trans
    rw [mul_comm C,mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_mul_pos_left (hp.trans_le hs))
    calc
      _ ≤ P.card*V.card := h
      _ ≤ C*s*V.card := Nat.mul_le_mul_right _ hs
      _ = s*(C*V.card) := by ring
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hy).2
  exact ⟨(mem_filter.mp h₁).2.2,h₂⟩

end Directions.BandGap.Lift.TwoObserver.Selection
