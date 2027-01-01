/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatBudget

/-!
# Short edges in a product and aggregation by cell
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

theorem time_symm (P : Finset ℂ) (e : ℂ × ℂ) : time P e.swap = time P e :=
  tick_symm P e.2 e.1

theorem short_first (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e)
    (hf : ∀ e ∈ E, e.1=x ∧ Close H t (time P e)) : E.card ≤ K*(2*H+1) := by
  rw [← card_image_of_injective E Prod.swap_injective]
  apply short_batch (t:=t) (y:=x) hc
  · intro f h
    obtain ⟨e,he',rfl⟩ := mem_image.mp h
    exact (he _ he').swap
  intro f h
  obtain ⟨e,he',rfl⟩ := mem_image.mp h
  refine ⟨(hf _ he').1,?_⟩
  rw [tick_symm]
  exact (hf _ he').2

theorem short_labels {U : Finset ℕ} (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e) (ht : ∀ e ∈ E, time P e ∈ U)
    (hy : ∀ e ∈ E, e.2 ∈ Y) : E.card ≤ K*U.card*Y.card := by
  rw [mul_right_comm]
  apply card_le_mul_card_image_of_maps_to (f:=time P) ht
  intro t _
  apply (label_fibers (t:=t) hc (fun _ h => he _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact hy _ (mem_filter.mp hf).1

theorem short_product {U : Finset ℕ} (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e) (ht : ∀ e ∈ E, time P e ∈ U)
    (hs : E ⊆ X ×ˢ Y) : E.card ≤ K*U.card*min X.card Y.card := by
  rw [mul_min]
  apply le_min
  · rw [← card_image_of_injective E Prod.swap_injective]
    apply short_labels hc
    · intro f h
      obtain ⟨e,he',rfl⟩ := mem_image.mp h
      exact (he _ he').swap
    · intro f h
      obtain ⟨e,he',rfl⟩ := mem_image.mp h
      rw [time_symm]
      exact ht _ he'
    intro f h
    obtain ⟨e,he',rfl⟩ := mem_image.mp h
    exact (mem_product.mp (hs he')).1
  exact short_labels hc he ht (fun _ h => (mem_product.mp (hs h)).2)

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

def minor (c : ℤ × ℤ) := min (h.xs c.1).card (h.ys c.2).card
def major (c : ℤ × ℤ) := max (h.xs c.1).card (h.ys c.2).card

theorem area (c : ℤ × ℤ) : (h.product c).card = h.major c*h.minor c := by
  rw [product,card_product,major,minor,max_mul_min]

theorem major_le (c : ℤ × ℤ) : h.major c ≤ (h.xs c.1).card+(h.ys c.2).card := by
  unfold major
  omega

theorem at_most (hs : G ⊆ F) (hc : ∀ e ∈ G, h.key e=c₁) :
    G ⊆ h.product c₁ := by
  intro e he
  rw [←hc _ he]
  exact h.owned (hs he)

theorem short_cost (hs : G ⊆ F) (hc : ∀ e ∈ G, h.key e=c₁) :
    G.card ≤ K*(h.labels c₁).card*h.minor c₁ :=
  short_product h.clean (fun _ h' => h.narrow.short _ (hs h'))
    (fun _ h' => h.owns_time (h.at_most hs hc h')) (h.at_most hs hc)

theorem collect (hs : E ⊆ F) (A : ℤ × ℤ → ℕ) (ha : 0 < a)
    (hA : ∑ c ∈ h.grid, A c ≤ a*P.card^2)
    (hb : ∀ c ∈ h.grid, ∀ G ⊆ E, (∀ e ∈ G, h.key e=c) → G.Nonempty → a*q*G.card ≤ A c) :
    q*E.card ≤ P.card^2 := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [←mul_assoc,←sum_keys h.key (A:=E) (U:=h.grid) (fun _ h' => h.keys (hs h')),mul_sum]
  apply le_trans _ hA
  apply sum_le_sum
  intro c hc
  rcases (E.filter fun e => h.key e=c).eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,card_empty,mul_zero]
    exact Nat.zero_le _
  exact hb c hc _ (filter_subset _ _) (fun _ h' => (mem_filter.mp h').2) h₀

theorem collect_area (hs : E ⊆ F)
    (hb : ∀ c ∈ h.grid, ∀ G ⊆ E, (∀ e ∈ G, h.key e=c) → G.Nonempty →
      q*G.card ≤ (h.product c).card) : q*E.card ≤ P.card^2 := by
  apply h.collect (a:=1) hs (fun c => (h.product c).card) (by decide)
  · rw [one_mul];exact h.blocks_sum
  simpa using hb

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
