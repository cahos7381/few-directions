/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ColumnTime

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

def light (L : ℝ) (d K : ℕ) (x : State B) (m : ℕ) :=
  (Tail.axis m).filter fun t => Live L (row x t) ∧ ¬Heavy L d K (row x t)

def load (L : ℝ) (x : State B) (m : ℕ) (t : ℤ) := (parts L (row x t) m).card

structure Budget (L : ℝ) (x : State B) (A n d K q : ℕ) : Prop where
  tags : q * (light L d K x (A*n)).card ≤ n
  sites : q*(d+1)*(∑ t ∈ light L d K x (A*n), load L x (A*n) t) ≤ n^2

theorem budget_aux {A q : ℕ} (hA : 0 < A) (hn : 0 < n) (hk : K ≤ A*n)
    (hf : 6*A*q * (Rank.badSet (first L d) x (A*n)).card ≤ n)
    (hl : 6*A*q*(d+1) * (Rank.badSet (last L d K) x (A*n)).card ≤ n) :
    Budget L x A n d K q := by
  let M := A*n
  let J := light L d K x M
  let F := Rank.badSet (first L d) x M
  let H := Rank.badSet (last L d K) x M
  have hs (t) (ht : t ∈ J \ H) :
      t ∈ F ∧ (d+1)*load L x M t ≤ 3*M := by
    obtain ⟨ht,hh⟩ := mem_sdiff.mp ht
    obtain ⟨ht,ha,he⟩ := mem_filter.mp ht
    have hr : Ready L d K (row x t) := by
      by_contra hh'
      exact hh (mem_filter.mpr ⟨ht,hh'⟩)
    have hb : ¬Bright L d (row x t) := fun hb => he ⟨hb,hr.1 hb⟩
    exact ⟨mem_filter.mpr ⟨ht,ha,hb⟩,hr.2 hb M hk⟩
  have ht : (J \ H).card ≤ F.card := card_le_card (fun t h => (hs t h).1)
  have hu : (J ∩ H).card ≤ H.card := card_le_card inter_subset_right
  have hv : J.card ≤ F.card + H.card := by
    rw [←card_sdiff_add_card_inter J H]
    exact Nat.add_le_add ht hu
  change 6*A*q * F.card ≤ n at hf
  change 6*A*q*(d+1) * H.card ≤ n at hl
  have h₀ : 2 ≤ 6*A := by omega
  have h₁ : 2 ≤ 6*A*(d+1) := h₀.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  constructor
  · change q * J.card ≤ n
    have h₂ := Nat.mul_le_mul_left q hv
    have h₃ := Nat.mul_le_mul_right (q*F.card) h₀
    have h₄ := Nat.mul_le_mul_right (q*H.card) h₁
    linarith only [hf,hl,h₂,h₃,h₄]
  have h₂ : (d+1)*(∑ t ∈ J \ H, load L x M t) ≤ F.card * (3*M) := by
    rw [mul_sum]
    apply le_trans _ (Nat.mul_le_mul_right _ ht)
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s:=J \ H) (fun t ht => (hs t ht).2)
  have h₃ : (∑ t ∈ J ∩ H, load L x M t) ≤ H.card * (3*M) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hu)
    have hbound (t) : load L x M t ≤ 3*M := by
      exact (card_filter_le _ _).trans (by rw [Tail.size_axis]; unfold M; nlinarith)
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=J ∩ H) (fun t _ => hbound t)
  change q*(d+1)*(∑ t ∈ J, load L x M t) ≤ n^2
  have he : J \ (J ∩ H) = J \ H := by ext; simp
  rw [←sum_sdiff (show J ∩ H ⊆ J from inter_subset_left),he]
  have h₄ := Nat.mul_le_mul_left q h₂
  have h₅ := Nat.mul_le_mul_left (q*(d+1)) h₃
  dsimp only [M] at h₄ h₅ ⊢
  linarith only [h₄,h₅,Nat.mul_le_mul_right n hf,Nat.mul_le_mul_right n hl]

theorem Steady.budget (h : Steady L x) (A q : ℕ) (hA : 0 < A) :
    ∃ d K, ∀ᶠ n : ℕ in atTop, Budget L x A n d K q := by
  obtain ⟨d,hd⟩ := h.one (A*(6*A*q))
  obtain ⟨K,hK⟩ := h.two d (A*(6*A*q*(d+1)))
  have hmul : StrictMono fun n : ℕ => A*n := fun _ _ hlt => Nat.mul_lt_mul_of_pos_left hlt hA
  refine ⟨d,K,?_⟩
  filter_upwards [hmul.tendsto_atTop.eventually hd,hmul.tendsto_atTop.eventually hK,
    hmul.tendsto_atTop.eventually (eventually_ge_atTop K),eventually_gt_atTop 0]
    with n hf hl hk hn
  rw [mul_assoc A] at hf hl
  exact budget_aux hA hn hk (Nat.le_of_mul_le_mul_left hf.le hA)
    (Nat.le_of_mul_le_mul_left hl.le hA)

end Column
end Drawing
end Directions.BandGap.Lift.Rank.Wild
