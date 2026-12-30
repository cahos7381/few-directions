/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoSides
public import Frontier.Flows.DuoMark

/-!
# A uniform alternative for two velocities in a marked ambient set
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


open Wiring Wiring.Sectors Observers

theorem few_outside {W U : Finset ℤ} {Z : Finset ℂ} {d : ℕ} (hd : 0 < d)
    (hi : 2*q*(W \ U).card < T)
    (hu : 2*q*d*(U.image Q \ Z).card < d*T) :
    q*(W.image Q \ Z).card < T := by
  have hh : W.image Q \ Z ⊆ (W \ U).image Q ∪ (U.image Q \ Z) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases h : i ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ h,hz⟩)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,h⟩))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left q (((card_le_card hh).trans (card_union_le ..)).trans
    (Nat.add_le_add card_image_le le_rfl)))
  rw [mul_comm (2*q),mul_assoc d] at hu
  have hm := (mul_lt_mul_iff_right₀ hd).mp hu
  rw [mul_assoc 2 q] at hm hi
  rw [mul_add]
  omega

theorem duo_alternative (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (hw : P.Settled ω) (hn : ¬P.Three ω) (C q : ℕ) :
    ∃ k H : ℕ, 0 < k ∧ ∀ t : ℕ, ∀ᶠ T in atTop, ∀ {J : ℕ}
      {Q D : ℤ → ℂ} {G : Set ℂ} {Z : Finset ℂ} {α : ℝ},
      P.RayPlot ω J ((C+1)*T) Q D G → P.Faithful ω Q ((C+1)*T) →
      Set.InjOn Complex.re ↑Z → Set.InjOn (level α) ↑Z → Span Z ((Tail.axis ((C+1)*T)).image Q) α →
      q*(P.skipped ω Q Z ((C+1)*T) T H k t).card < T^2 := by
  obtain ⟨a,b,hab,ha⟩ := two_values hn
  let k := markFactor C q
  let r := 10051*k
  let s := 4*q*(3*(C+1))
  have hk := markFactor_pos C q
  obtain ⟨d,h₁,h₂⟩ := hw.mixed_window hd hs (abs_pos.mpr (sub_ne_zero.mpr hab)) C (s+2*r)
  have hd₀ : 0 < d := by omega
  have hh : ∀ i, P.speed ω i ∈ ({a,b} : Finset ℝ) := by
    intro i
    simpa only [mem_insert,mem_singleton] using ha i
  obtain ⟨H,hH⟩ := carry_uncovered hd hs he hh (d^2*(4*q)) (2*r*d)
  have hu : Tendsto (fun T : ℕ => d*T) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro T
    simpa only [one_mul,id_eq] using Nat.mul_le_mul_right T (show 1 ≤ d from hd₀)
  refine ⟨5024*k,H,Nat.mul_pos (by omega) hk,?_⟩
  intro t
  filter_upwards [h₂,hu.eventually hH,eventually_gt_atTop (10050*k),
    eventually_ge_atTop (2*(5024*k)*t)] with T ht hT ht₁ ht₂
  intro J Q D G Z α hp hf hz hi hspan
  by_contra! hc
  obtain ⟨I,hi',hu',hwin⟩ := ht
  rw [add_mul] at hu'
  have hx : s*(Tail.axis ((C+1)*T) \ I).card < T := by omega
  have hy : 2*r*(Tail.axis ((C+1)*T) \ I).card < T := by omega
  let E := P.skipped ω Q Z ((C+1)*T) T H (5024*k) t
  obtain ⟨X,Y,u,v,hI,hX,hY,hxy,hdense⟩ := select_sides hab ha hi' hx hwin
    (show E ⊆ P.exchanges ω ((C+1)*T) T from filter_subset ..) hc
  have hm : (d*T)^2 ≤ d^2*(4*q)*(E ∩ X ×ˢ Y).card := by
    rw [mul_pow,mul_assoc (d^2)]
    exact Nat.mul_le_mul_left _ hdense
  have hmiss : ∀ p ∈ E ∩ X ×ˢ Y, ¬P.Duo ω Q ((C+1)*T) H p.1 p.2 :=
    fun _ h => (mem_filter.mp (mem_inter.mp h).1).2.2
  rw [hI] at hi'
  obtain ⟨U,hf',hg,hn'⟩ := hT (Nat.mul_le_mul_right _ h₁) hp hf (subset_union_left.trans hi')
    (subset_union_right.trans hi') hX hY inter_subset_right hxy hspan.1 hm hmiss
  rw [←hI] at hn'
  exact hc.not_gt (skip_span hz hf' hg hi hspan hp rfl (few_outside hd₀ hy hn') ht₁ ht₂)

end Flow

end Directions.BandGap.Lift.Rank.Wild
