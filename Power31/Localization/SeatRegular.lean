/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatCollect

/-!
# Removing excessive spans and unbalanced products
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

def Within (C : ℕ) (c : ℤ × ℤ) := (h.labels c).card ≤ C*h.minor c
def Comparable (C : ℕ) (c : ℤ × ℤ) := h.major c ≤ C*h.minor c

def spanLimit (D q : ℕ) := (2*D+1)*q
def sizeLimit (D K q : ℕ) := q*K*spanLimit D q
def ratio (D K q : ℕ) := spanLimit D q + sizeLimit D K q + 1

theorem sparse_span (hD : (lines P).card ≤ D*P.card) (q : ℕ) :
    Saves P q F (fun e => h.Within (spanLimit D q) (h.key e)) := by
  apply h.collect (a:=2*D+1) (filter_subset _ _) h.cost (Nat.succ_pos _)
  · exact (h.cost_bound hD).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro c _ G hs hc hg
  obtain ⟨e,he⟩ := hg
  have hn := (mem_filter.mp (hs he)).2
  dsimp only at hn
  rw [hc e he] at hn
  unfold Within at hn
  have hh := le_of_not_ge hn
  have hx := card_le_card (h.at_most (hs.trans (filter_subset _ _)) hc)
  change spanLimit D q*G.card ≤ _
  calc
    _ ≤ spanLimit D q*(h.product c).card := Nat.mul_le_mul_left _ hx
    _ = spanLimit D q*h.minor c*h.major c := by rw [h.area];ring
    _ ≤ _ := Nat.mul_le_mul hh (h.major_le c)

def BalancedIf (D q : ℕ) (c : ℤ × ℤ) :=
  h.Within (spanLimit D q) c → h.Comparable (sizeLimit D K q) c

theorem sparse_size (D q : ℕ) :
    Saves P q F (fun e => h.BalancedIf D q (h.key e)) := by
  apply h.collect_area (filter_subset _ _)
  intro c _ G hs hc hg
  obtain ⟨e,he⟩ := hg
  have hn := (mem_filter.mp (hs he)).2
  dsimp only at hn
  rw [hc e he] at hn
  unfold BalancedIf Within Comparable at hn
  obtain ⟨hh,hb⟩ := not_imp.mp hn
  have hx := h.short_cost (hs.trans (filter_subset _ _)) hc
  calc
    _ ≤ q*(K*(spanLimit D q*h.minor c)*h.minor c) :=
      Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)))
    _ = sizeLimit D K q*h.minor c*h.minor c := by unfold sizeLimit;ring
    _ ≤ _ := by rw [h.area];exact Nat.mul_le_mul_right _ (le_of_not_ge hb)

structure Regular (h : Geometry P F K) (C : ℕ) (c : ℤ × ℤ) : Prop where
  span : h.Within C c
  size : h.Comparable C c

theorem regular (hd : Dense P d F) (hD : (lines P).card ≤ D*P.card) :
    ∃ G ⊆ F, Dense P (2*d) G ∧
      ∀ e ∈ G, h.Regular (ratio D K (4*d)) (h.key e) := by
  obtain ⟨G,hg,hd',hh⟩ := hd.select (h.sparse_span hD _) (h.sparse_size D _)
  refine ⟨G,hg,hd',fun e he => ?_⟩
  obtain ⟨h₁,h₂⟩ := hh _ he
  refine ⟨le_trans h₁ ?_,le_trans (h₂ h₁) ?_⟩
  · apply Nat.mul_le_mul_right
    unfold ratio
    omega
  apply Nat.mul_le_mul_right
  unfold ratio
  omega

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
