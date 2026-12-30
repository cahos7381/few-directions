module

public import Addenda.Asymptotics.SlopeSum29Bins

/-!
# A scale free of intermediate corrections

The requested reach can be any function of the population bound at the
chosen scale. If a correction interferes, skip it and increase that bound
before requesting the reach at the next scale.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


def above (F : Finset ℝ) (g : ℝ) := F.filter fun f => g < 2*|f|

structure Scale (Y F : Finset ℝ) (H R : ℕ) (g : ℝ) : Prop where
  mem : g ∈ Y
  pos : 0 < g
  count : (core Y g).card ≤ H
  small : ∀ f ∈ F, |f| ≤ (R:ℝ)*g → 2*|f| ≤ g

theorem jump (h : Approx S Y F C n) (hg : 0 < g)
    (ht : (core Y g).card ≤ H) (hr : 1 ≤ R)
    (hn : C*(H*((2*(2*R)+1)*C)) < n)
    (hf : ¬∀ f ∈ F, |f| ≤ (R:ℝ)*g → 2*|f| ≤ g) :
    ∃ t ∈ Y, 0 < t ∧ (core Y t).card ≤ H*((2*(2*R)+1)*C)+2 ∧
      (above F t).card < (above F g).card := by
  push Not at hf
  obtain ⟨f,hf,h₁,h₂⟩ := hf
  have hh := h.bins hg ht (2*R)
  have hu : (core Y ((↑(2*R):ℝ)*g)).card < Y.card := by
    by_contra! hw
    exact hn.not_ge (h.size.trans (Nat.mul_le_mul_left C (hw.trans hh)))
  obtain ⟨t,ht',he,hc⟩ := larger h.flip hu
  push_cast at he
  have hv : g < t := lt_of_le_of_lt (le_mul_of_one_le_left hg.le (by
    exact_mod_cast (show 1 ≤ 2*R by omega))) he
  refine ⟨t,ht',hg.trans hv,hc.trans (Nat.add_le_add_right hh 2),card_lt_card ?_⟩
  constructor
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hv.trans hx'⟩
  intro hi
  have hx := (mem_filter.mp (hi (mem_filter.mpr ⟨hf,h₂⟩))).2
  linarith only [he,hx,h₁]

theorem scale_descent (C : ℕ) (R : ℕ → ℕ) (hr : ∀ h, 1 ≤ R h) (k H : ℕ) :
    ∃ B N : ℕ, ∀ (S Y F : Finset ℝ) (n : ℕ), N ≤ n → Approx S Y F C n →
      ∀ g ∈ Y, 0 < g → (core Y g).card ≤ H → (above F g).card ≤ k →
      ∃ h ≤ B, 0 < h ∧ ∃ t, Scale Y F h (R h) t := by
  induction k generalizing H with
  | zero =>
    refine ⟨H,0,fun _ Y F _ _ h g hx hg ht hk => ⟨H,le_rfl,?_,g,hx,hg,ht,?_⟩⟩
    · exact lt_of_lt_of_le (card_pos.mpr ⟨0,mem_filter.mpr
        ⟨h.zero,by simpa only [abs_zero] using hg.le⟩⟩ : 0 < (core Y g).card) ht
    intro f hf _
    by_contra! he
    have : 0 < (above F g).card := card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,he⟩⟩
    omega
  | succ k ih =>
    let D := H*((2*(2*R H)+1)*C)
    obtain ⟨B,N,h'⟩ := ih (D+2)
    refine ⟨B+H,N+C*D+1,fun S Y F n hn h g hx hg ht hk => ?_⟩
    by_cases hs : ∀ f ∈ F, |f| ≤ (R H:ℝ)*g → 2*|f| ≤ g
    · have hp : 0 < (core Y g).card := card_pos.mpr ⟨0,mem_filter.mpr
        ⟨h.zero,by simpa only [abs_zero] using hg.le⟩⟩
      exact ⟨H,by omega,hp.trans_le ht,g,hx,hg,ht,hs⟩
    obtain ⟨t,h₁,h₂,h₃,h₄⟩ := jump h hg ht (hr H) (show C*D < n by omega) hs
    obtain ⟨j,hj,hh⟩ := h' S Y F n (by omega) h t h₁ h₂ h₃ (by omega)
    exact ⟨j,by omega,hh⟩

theorem scales (C : ℕ) (R : ℕ → ℕ) (hr : ∀ h, 1 ≤ R h) :
    ∃ B N : ℕ, ∀ (S Y F : Finset ℝ) (n : ℕ), N ≤ n → Approx S Y F C n →
      ∃ h ≤ B, 0 < h ∧ ∃ t, Scale Y F h (R h) t := by
  obtain ⟨B,N,hh⟩ := scale_descent C R hr C 3
  refine ⟨B,N+C+1,fun S Y F n hn h => ?_⟩
  obtain ⟨g,hg,h₁,h₂⟩ := start h (by omega)
  exact hh S Y F n (by omega) h g hg h₁ h₂ ((card_filter_le _ _).trans h.fixed)

end Directions.SlopeSum
