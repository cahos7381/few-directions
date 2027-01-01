/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ColumnSites

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Second

namespace Column
variable {L : ℝ} {d m n K : ℕ} {t a b : ℤ}

def Live (L : ℝ) (x : State B) := ∃ i, x ∈ part L i

def Bright (L : ℝ) (d : ℕ) (x : State B) :=
  ∀ᶠ m : ℕ in atTop, m ≤ (d+1)*(parts L x m).card

def Pair (L : ℝ) (K : ℕ) (x : State B) (m : ℕ) (U : Finset ℤ) :=
  ∃ i ∈ Tail.axis m, ∃ k ∈ Tail.axis m, i ∉ U ∧ k ∉ U ∧ link L x i k ∧
    level K ≤ |scale L x i-scale L x k|

def Robust (L : ℝ) (d K : ℕ) (x : State B) :=
  ∀ m ≥ K, ∀ U : Finset ℤ, 8*(d+1)*U.card < m → Pair L K x m U

def Heavy (L : ℝ) (d K : ℕ) (x : State B) :=
  Bright L d x ∧ Robust L d K x

def Scarce (L : ℝ) (d K : ℕ) (x : State B) :=
  ∀ m ≥ K, (d+1)*(parts L x m).card ≤ 3*m

def Ready (L : ℝ) (d K : ℕ) (x : State B) :=
  (Bright L d x → Robust L d K x) ∧ (¬Bright L d x → Scarce L d K x)

theorem Bright.mono (h : Bright L d x) (hn : d ≤ n) : Bright L n x := by
  filter_upwards [h] with m hm
  exact hm.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn))

theorem Bright.live (h : Bright L d x) : Live L x := by
  obtain ⟨m,hm,hh⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hp : 0 < (parts L x m).card := Nat.pos_of_ne_zero fun he => by simp [he,hh.not_ge] at hm
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem Good.bright (h : Good L x) (hl : Live L x) : ∃ d, Bright L d x := by
  obtain ⟨d,_,h₀⟩ := h.freq hl
  refine ⟨d,?_⟩
  filter_upwards [h₀] with m hm
  apply (hm 0 (by simp only [Tail.axis,mem_Icc]; omega)).trans
  apply Nat.mul_le_mul (Nat.le_succ _)
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨?_,he⟩
  simp only [interval,Tail.axis,mem_Icc] at hi ⊢
  omega

theorem Good.scarce (h : Good L x) (hn : ¬Bright L d x) : ∃ K, Scarce L d K x := by
  obtain ⟨γ,hg⟩ := h.fraction
  let D := ((d:ℝ)+1)
  have hd : 0 < D := by unfold D; positivity
  have hγ : γ ≤ 1/(2*D) := by
    by_contra! hγ
    apply hn
    filter_upwards [hg.eventually (lt_mem_nhds hγ)] with m hm
    change 1/(2*D) < (2*(m:ℝ)+1)⁻¹*(parts L x m).card at hm
    rw [←div_eq_inv_mul,div_lt_div_iff₀ (by positivity) (by positivity)] at hm
    have hx : (m:ℝ) ≤ D*(parts L x m).card := by linarith
    unfold D at hx
    exact_mod_cast hx
  have h₀ : γ < 1/D := hγ.trans_lt (one_div_lt_one_div_of_lt hd (by linarith))
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hg.eventually (gt_mem_nhds h₀)).and
    (eventually_ge_atTop 1))
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨h₁,h₂⟩ := hK m hm
  change (2*(m:ℝ)+1)⁻¹*(parts L x m).card < 1/D at h₁
  rw [←div_eq_inv_mul,div_lt_div_iff₀ (by positivity) hd] at h₁
  have hx : D*(parts L x m).card ≤ 3*(m:ℝ) := by
    linarith only [h₁,show (1:ℝ) ≤ m by exact_mod_cast h₂]
  unfold D at hx
  exact_mod_cast hx

theorem Robust.mono (h : Robust L d K x) (hn : K ≤ n) : Robust L d n x := by
  intro m hm U hU
  obtain ⟨i,hi,k,hk,hi',hk',he,hs⟩ := h m (hn.trans hm) U hU
  exact ⟨i,hi,k,hk,hi',hk',he,(level_anti hn).trans hs⟩

theorem Ready.mono (h : Ready L d K x) (hn : K ≤ n) : Ready L d n x :=
  ⟨fun hb => (h.1 hb).mono hn,fun hb m hm => h.2 hb m (hn.trans hm)⟩

end Column
end Drawing
end Directions.BandGap.Lift.Rank.Wild
