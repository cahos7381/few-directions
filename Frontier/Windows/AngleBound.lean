/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleSpacings

/-!
# Frequency bound for an oversized companion at either endpoint
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {A₀ r : ℝ} {W : ℕ → ℝ}

theorem packed_total (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (he : E ⊆ P.offDiag) (hr : 0 < r) (hp : Packed E (spread A₀) r)
    (hq : 0 < q) (hg : ∀ e ∈ E, Gap P W M e)
    (hd : ∀ e ∈ E, Drift P A₀ (limitRatio A₀ q) W e)
    (hm : (lines P).card ≤ D*P.card) :
    q*E.card ≤ (5*(M*M)+2)*D*P.card^2 := by
  let V := E \ blind P q E
  let m := (slopeSet P).card
  have hu : V.filter (fun e => label P e ∈ range m) = V := by
    apply filter_true_of_mem
    intro e hh
    exact mem_range.mpr (label_bound (he (mem_sdiff.mp hh).1))
  have h : q*V.card ≤ (lines P).card*(5*(M*M)*P.card) := by
    have h' := sum_le_sum (s:=range m) (fun t _ => packed_column hc hA he hr hp hq hg hd t)
    unfold select at h'
    change ∑ t ∈ range m, q*(V.filter fun e => label P e = t).card ≤ _ at h'
    rw [←mul_sum,sum_card_fiberwise_eq_card_filter,hu,sum_const,smul_eq_mul,card_range] at h'
    rw [card_lines]
    exact h'.trans (Nat.mul_le_mul_right _ card_image_le)
  have h₁ := blind_bound he q
  have h₂ : E ⊆ V ∪ blind P q E := by
    intro e hh
    by_cases h : e ∈ blind P q E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hh,h⟩)
  apply (Nat.mul_le_mul_left _ ((card_le_card h₂).trans (card_union_le ..))).trans
  rw [mul_add]
  calc
    _ ≤ (lines P).card*(5*(M*M)*P.card)+2*P.card*(lines P).card :=
      Nat.add_le_add h h₁
    _ ≤ D*P.card*(5*(M*M)*P.card)+2*P.card*(D*P.card) := by gcongr
    _ = _ := by ring

def horizonCost (q D L M : ℕ) :=
  extractCost (q+1) L * ((5*(M*M)+2)*D) + 1

def horizon (q D L M : ℕ) (A : ℝ) := limitRatio A (horizonCost q D L M)

theorem horizon_pos (q D L M : ℕ) (hA : 1 ≤ A₀) : 0 < horizon q D L M A₀ := by
  have hF : 0 < spread A₀ := lt_of_lt_of_le zero_lt_one (spread_large hA)
  have h' : 0 < A₀ := lt_of_lt_of_le zero_lt_one hA
  unfold horizon limitRatio horizonCost
  positivity

/-- The spacing function may depend arbitrarily on the actual column.
It need not be monotone or comparable at adjacent columns. -/
theorem steps_bound (q D L M : ℕ) (hA : 1 ≤ A₀)
    (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hn : 0 < P.card) (hh : 18*(12*(q+1))*B ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (W : ℕ → ℝ) :
    q*(steps P L M A₀ (horizon q D L M A₀) W).card < P.card^2 := by
  let E := steps P L M A₀ (horizon q D L M A₀) W
  by_contra! h
  have hd : P.card^2 ≤ (q+1)*E.card := h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have he : E ⊆ P.offDiag := filter_subset ..
  obtain ⟨U,hU,hU',r,hr,hp⟩ := supported_packed hc hA hb hn (Nat.succ_pos q) hh he
    (L:=L) (fun _ h => (mem_filter.mp h).2.1) hd
  have h₁ : horizonCost q D L M*U.card ≤ (5*(M*M)+2)*D*P.card^2 :=
    packed_total hc hA (hU.trans he) hr hp (Nat.succ_pos _)
      (W:=W) (fun _ h => (mem_filter.mp (hU h)).2.2.1)
      (fun _ h => (mem_filter.mp (hU h)).2.2.2) hm
  have h₂ : 0 < U.card := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,mul_zero] at hU'
    exact (pow_pos hn 2).not_ge hU'
  unfold horizonCost at h₁
  have h₃ := Nat.mul_le_mul_left ((5*(M*M)+2)*D) hU'
  linarith only [h₁,h₂,h₃]

end Directions.BandGap.Lift.Angles
