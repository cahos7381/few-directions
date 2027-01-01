/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatRegular

/-!
# Clipping the two ends of an observed row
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
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

def Earlier (P : Finset ℂ) (F : Finset (ℂ × ℂ)) (W : ℕ) (e : ℂ × ℂ) :=
  ∃ f ∈ F, f.1=e.1 ∧ time P f+W ≤ time P e

def Later (P : Finset ℂ) (F : Finset (ℂ × ℂ)) (W : ℕ) (e : ℂ × ℂ) :=
  ∃ f ∈ F, f.1=e.1 ∧ time P e+W ≤ time P f

def Bracket (P : Finset ℂ) (F : Finset (ℂ × ℂ)) (W : ℕ) (e : ℂ × ℂ) :=
  Earlier P F W e ∧ Later P F W e

theorem Bracket.braces (hb : Bracket P F W e) (hj : Close W (time P e) j) :
    (∃ f ∈ F, f.1=e.1 ∧ time P f ≤ j) ∧ (∃ f ∈ F, f.1=e.1 ∧ j ≤ time P f) := by
  obtain ⟨⟨f,hf,h₁,h₂⟩,g,hg,h₃,h₄⟩ := hb
  unfold Close at hj
  exact ⟨⟨f,hf,h₁,by omega⟩,g,hg,h₃,by omega⟩

theorem short_rows (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hx : ∀ e ∈ E, e.1 ∈ X)
    (hc' : ∀ e ∈ E, ∀ f ∈ E, e.1=f.1 → time P e ≤ time P f+W) :
    E.card ≤ K*(2*W+1)*X.card := by
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) hx
  intro x _
  let V := E.filter fun e => e.1=x
  change V.card ≤ _
  rcases V.eq_empty_or_nonempty with hv|⟨e,h₁⟩
  · simp [hv]
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h₁
  apply short_first (x:=x) (t:=time P e) hc (fun _ h => he _ (mem_filter.mp h).1)
  intro f hf
  obtain ⟨hf,hx⟩ := mem_filter.mp hf
  have hh := h₂.trans hx.symm
  exact ⟨hx,by unfold Close;have := hc' _ h₁ _ hf hh;have := hc' _ hf _ h₁ hh.symm;omega⟩

def fringe (K W : ℕ) := 2*(K*(2*W+1))

theorem fringe_cost (hc : Rank.Projection.Clean P) (he : ∀ e ∈ E, Angles.Short P K e)
    (hx : ∀ e ∈ E, e.1 ∈ X) (hs : E ⊆ F) (hb : ∀ e ∈ E, ¬Bracket P F W e) :
    E.card ≤ fringe K W*X.card := by
  let U := E.filter fun e => ¬Earlier P F W e
  let V := E.filter fun e => ¬Later P F W e
  have hh : E ⊆ U ∪ V := by
    intro e h
    by_cases he' : Earlier P F W e
    · exact mem_union_right _ (mem_filter.mpr ⟨h,fun h' => hb _ h ⟨he',h'⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,he'⟩)
  apply ((card_le_card hh).trans (card_union_le ..)).trans
  rw [fringe,mul_assoc,two_mul]
  apply Nat.add_le_add
  · apply short_rows hc (fun _ h => he _ (mem_filter.mp h).1) (fun _ h => hx _ (mem_filter.mp h).1)
    intro e he f hf heq
    exact le_of_not_gt fun hn => (mem_filter.mp he).2 ⟨f,hs (mem_filter.mp hf).1,heq.symm,hn.le⟩
  apply short_rows hc (fun _ h => he _ (mem_filter.mp h).1) (fun _ h => hx _ (mem_filter.mp h).1)
  intro e he f hf heq
  exact le_of_not_gt fun hn => (mem_filter.mp hf).2 ⟨e,hs (mem_filter.mp he).1,heq,hn.le⟩

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

theorem pin_row (he : e ∈ F) (hb : Bracket P F W e)
    (hu : u ∈ lhs F) (hn : e.1 ≠ u) (hj : Close W (time P e) (tick P e.1 u)) :
    h.xi e.1 = h.xi u := by
  obtain ⟨⟨f,hf,h₁,h₂⟩,g,hg,h₃,h₄⟩ := hb.braces hj
  unfold time at h₂ h₄
  rw [h₁] at h₂
  rw [h₃] at h₄
  exact h.pin (mem_image_of_mem _ he) hu hn (mem_image_of_mem _ hf) (mem_image_of_mem _ hg) h₂ h₄

include h in
theorem pin_trim (hs : E ⊆ F) (hq : q*fringe K W ≤ P.card) :
    Saves P q E (Bracket P F W) := by
  let U := E.filter fun e => ¬Bracket P F W e
  have hu : U ⊆ F := (filter_subset _ _).trans hs
  have hh : U.card ≤ fringe K W*P.card := fringe_cost h.clean
    (fun _ h' => h.narrow.short _ (hu h'))
    (fun _ h' => h.narrow.inputs (mem_image_of_mem _ (hu h')))
    hu (fun _ h' => (mem_filter.mp h').2)
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [←mul_assoc,sq]
  exact Nat.mul_le_mul_right _ hq

theorem in_interval (hb : Bracket P (h.product c₁) W e)
    (hj : Close W (time P e) j) : j ∈ h.labels c₁ := by
  obtain ⟨⟨f,hf,_,h₂⟩,g,hg,_,h₄⟩ := hb.braces hj
  have hh := mem_range.mp (mem_filter.mp (h.owns_time hg)).1
  exact mem_filter.mpr ⟨mem_range.mpr (h₄.trans_lt hh),⟨f,hf,h₂⟩,g,hg,h₄⟩

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
