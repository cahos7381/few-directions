/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ScoreRoot

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

variable {ξ : ProbabilityMeasure Row.Speed} {M t : ℝ}

def Sparse (F : Packet D) (M : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ q : ℕ, ∀ᶠ n in atTop,
  ∃ J : Finset ℤ, q*J.card ≤ F.N n ∧ ∀ a, |F.momentAt n a| < 2 →
    ε < |Score.weighted L M (F.law n) (F.momentAt n a) (F.c n a)| → a.val ∈ J

theorem scaled_card {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (k : ℕ) (hk : 1/(α*β) < k) {n r s : ℕ} (hn : 0 < n)
    (hr : α*n < r) (hs : β*n < s) : n^2 < k*(r*s) := by
  have hu : 1 < (k:ℝ)*(α*β) := (div_lt_iff₀ (by positivity)).mp hk
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have he := (mul_lt_mul_of_pos_right hr (show 0 < β*n by positivity)).trans
    (mul_lt_mul_of_pos_left hs hr')
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ)^2 < k*((r:ℝ)*s) := by
    linarith only [mul_lt_mul_of_pos_right hu (show (0:ℝ) < (n:ℝ)^2 by positivity),
      mul_lt_mul_of_pos_left he hk']
  exact_mod_cast ht

theorem Sparse.blocked (h : F.Sparse M) {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ X Y : Finset (people x L),
      α*F.size n < X.card → β*F.size n < Y.card →
      (∀ p ∈ X, p.val ∈ F.horizon n) → (∀ p ∈ Y, p.val ∈ F.horizon n) →
      (∀ p ∈ X, ∀ q ∈ Y, ∃ a, joins x L p q a ∧ |F.momentAt n a| < 2 ∧
        ε < |Score.weighted L M (F.law n) (F.momentAt n a) (F.c n a)|) → False := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(α*β))
  obtain ⟨u,hu⟩ := few_pairs (L:=L) D.drawn D.A k D.axis
  filter_upwards [F.grows.eventually hu,h ε he u] with n hn ht X Y hx hy hx' hy' he'
  obtain ⟨J,hJ,hj⟩ := ht
  have hu' := hn (X∪Y) (by
    intro p hp
    exact (mem_union.mp hp).elim (hx' p) (hy' p)) J hJ
  have hl : X.card*Y.card ≤ moment (X∪Y) J := by
    apply pairs_le subset_union_left subset_union_right
    intro p hp q hq
    obtain ⟨a,h₁,h₂,h₃⟩ := he' p hp q hq
    exact ⟨a,hj a h₂ h₃,h₁⟩
  exact (scaled_card ha hb k hk (F.pos n) hx hy).not_ge
    ((Nat.mul_le_mul_left k hl).trans hu')

theorem AlongLimit.zero (h : F.AlongLimit π) (hs : F.Sparse M)
    {P Q : MacroPoint} (hP : P ∈ (π:Measure MacroPoint).support)
    (hQ : Q ∈ (π:Measure MacroPoint).support) (hP' : P ≠ far) (hQ' : Q ≠ far)
    (hg : PairSignal.gap (P,Q) ≠ 0) (ht : |PairSignal.time (P,Q)| < 3/2) :
    Score.net L M π (PairSignal.time (P,Q)) (PairSignal.value (P,Q)) = 0 := by
  by_contra hv
  obtain ⟨ε,hε,W,hW,U,hU,V,hV,hh⟩ := Score.weighted_near hg ht hv
  obtain ⟨α,hα,hx⟩ := h.many hP hP' hU
  obtain ⟨β,hβ,hy⟩ := h.many hQ hQ' hV
  obtain ⟨n,⟨X,hX,hX'⟩,⟨Y,hY,hY'⟩,hn,hw⟩ :=
    (hx.and (hy.and ((hs.blocked hα hβ hε).and (show ∀ᶠ n in atTop, F.law n ∈ W from h hW)))).exists
  apply hn X Y hX hY (fun p hp => (hX' p hp).1) (fun q hq => (hY' q hq).1)
  intro p hp q hq
  obtain ⟨hgap,ht',he⟩ := hh _ hw _ (hX' p hp).2 _ (hY' q hq).2
  have hne : p ≠ q := by
    intro h
    exact hgap (by rw [h,PairSignal.gap,sub_self])
  obtain ⟨a,ha⟩ := D.drawn.edges hne
  obtain ⟨_,h₁,h₂⟩ := F.signal n ha
  rw [h₁] at ht'
  rw [h₁,h₂] at he
  exact ⟨a,ha,ht',he⟩

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
