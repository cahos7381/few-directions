/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatFringe

/-!
# Pointwise screening of small height bins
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

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

def Large (a : ℤ) := P.card ≤ (h.xs a).card^2

def Lonely (R : ℕ) (e : ℂ × ℂ) :=
  ∀ u ∈ h.xs (h.xi e.1), e.1 ≠ u → ¬Close (2*R) (time P e) (tick P e.1 u)

theorem company (hg : G.Nonempty) (hs : G ⊆ F) (hf : ∀ e ∈ G, e.1=x)
    (hl : ∀ e ∈ G, ¬h.Lonely R e) :
    G.card ≤ K*(2*(2*R)+1)*(h.xs (h.xi x)).card := by
  have hh (e) (he : e ∈ G) :
      ∃ u ∈ h.xs (h.xi x), Close (2*R) (tick P x u) (time P e) := by
    have h' := hl _ he
    unfold Lonely at h'
    push Not at h'
    obtain ⟨u,hu,_,ht⟩ := h'
    rw [hf _ he] at hu ht
    exact ⟨u,hu,by unfold Close at *;omega⟩
  obtain ⟨e,he⟩ := hg
  let f (a : ℂ × ℂ) := if ha : a ∈ G then (hh _ ha).choose else e.1
  have h₁ (a) (ha : a ∈ G) : f a ∈ h.xs (h.xi x) ∧
      Close (2*R) (tick P x (f a)) (time P a) := by
    simp only [f,dite_eq_left ha]
    exact (hh _ ha).choose_spec
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun _ ha => (h₁ _ ha).1)
  intro u _
  apply short_first (x:=x) (t:=tick P x u) h.clean
    (fun _ h' => h.narrow.short _ (hs (mem_filter.mp h').1))
  intro g hg'
  obtain ⟨hg₀,rfl⟩ := mem_filter.mp hg'
  exact ⟨hf _ hg₀,(h₁ _ hg₀).2⟩

theorem lonely_trim (hs : E ⊆ F) (hl : ∀ e ∈ E, ¬h.Large (h.xi e.1))
    (hq : (q*(K*(2*(2*R)+1)))^2 ≤ P.card) : Saves P q E (h.Lonely R) := by
  let G := E.filter fun e => ¬h.Lonely R e
  have hg : G ⊆ E := filter_subset _ _
  have hx (e) (he : e ∈ G) : e.1 ∈ P := h.narrow.inputs (mem_image_of_mem _ (hs (hg he)))
  change q*G.card ≤ _
  rw [←sum_keys Prod.fst (A:=G) (U:=P) hx,mul_sum,
      show P.card^2 = ∑ _x ∈ P, P.card by rw [sum_const,smul_eq_mul,sq]]
  apply sum_le_sum
  intro x _
  let U := G.filter fun e => e.1=x
  have hu : U ⊆ G := filter_subset _ _
  change q*U.card ≤ P.card
  rcases U.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  obtain ⟨e,he⟩ := h₀
  have hf (f) (hf : f ∈ U) : f.1=x := (mem_filter.mp hf).2
  have ha := h.company (R:=R) ⟨e,he⟩ ((hu.trans hg).trans hs) hf
    (fun _ h' => (mem_filter.mp (hu h')).2)
  have hb : (h.xs (h.xi x)).card^2 ≤ P.card := by
    rw [←hf _ he]
    exact le_of_not_ge (hl _ (hg (hu he)))
  apply (Nat.mul_le_mul_left _ ha).trans
  rw [←mul_assoc]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,sq P.card]
  exact Nat.mul_le_mul hq hb

theorem lonely_clear (he : e ∈ F) (hb : Bracket P F (2*R) e) (hl : h.Lonely R e)
    (hu : u ∈ lhs F) (hn : e.1 ≠ u) : ¬Close (2*R) (time P e) (tick P e.1 u) := by
  intro h'
  exact hl _ (mem_filter.mpr ⟨hu,(h.pin_row he hb hu hn h').symm⟩) hn h'

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
