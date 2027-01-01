/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitObservers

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

def loss (D : Kit x L) (n : ℕ) (E : Finset (people x L)) (δ : ℝ) :=
  (D.points n).filter fun p => Obscure (D.lights n) E δ p

def lost (D : Kit x L) (n : ℕ) (C : Fin 6 → Finset (people x L)) (δ : ℝ) :=
  univ.biUnion fun i => D.loss n (C i) δ

theorem loss_small (h : D.Stage n) (hc : D.Central n C)
    (hs : 2*(close (short x L) (D.A*n) δ).card ≤ (D.width n)^2) :
    D.width n * (D.lost n C δ).card ≤ 12*(close (short x L) (D.A*n) δ).card := by
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  have he (i : Fin 6) :
      D.width n * (D.loss n (C i) δ).card ≤ 2*(close (short x L) (D.A*n) δ).card := by
    apply obscure_count (P:=D.points n) (J:=D.lights n) (E:=C i) D.drawn
      (fun _ hp => core_axis hp) (fun _ hp => (mem_filter.mp hp).2)
      (filter_subset _ _) (fun p hp => (hc.good i p hp).1) _ h.narrow hs
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 90)).trans (hc.size i)
  have hh := sum_le_sum (s:=univ) (fun i _ => he i)
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hh
  linarith only [hh]

private theorem loss_aux {n m N H T : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hn : n ≤ 2*N*m) (hn' : 0 ≤ n) (hN : 0 < N)
    (h₁ : H ≤ (1/(8*N^2))*n^2) (h₂ : H ≤ (ε/(24*N))*n^2)
    (ht : 2*H ≤ m^2 → m*T ≤ 12*H) : T ≤ ε*n := by
  have hs : 2*H ≤ m^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₁
    apply le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
    nlinarith only [h₁,pow_le_pow_left₀ hn' hn 2]
  have hh := ht hs
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₂
  have ht' : 24*N*H ≤ ε*n^2 := by linarith only [h₂]
  apply le_of_mul_le_mul_left _ (mul_pos hN hm)
  linarith only [mul_le_mul_of_nonneg_left hh hN.le,ht',mul_le_mul_of_nonneg_left hn (mul_nonneg hε.le hn')]

theorem loss_bound (D : Kit x L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ C, D.Central n C →
      ((D.lost n C δ).card:ℝ) ≤ ε*n := by
  have hN : 0 < (D.N:ℝ) := by exact_mod_cast D.steps
  let κ := min (1/(8*(D.N:ℝ)^2)) (ε/(24*D.N))
  obtain ⟨δ,hδ,hk⟩ := D.diffuse κ (by unfold κ; positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [D.stages,hk] with n h hh C hc
  apply loss_aux (m:=(D.width n:ℝ)) hε (by exact_mod_cast h.wide)
    (by exact_mod_cast h.low : (n:ℝ) ≤ 2*D.N*D.width n) h.pos.le hN
    (hh.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
    (hh.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)))
  intro hs
  exact_mod_cast loss_small h hc (δ:=δ) (by exact_mod_cast hs)

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
