module

public import Addenda.Asymptotics.Power28Base

/-!
# Uniform sparse strips for the entire normalized class below two
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter Wiring Wiring.Sectors OpenAngle28
open scoped Topology

variable {P : Finset ℂ} {S : ℕ → Finset ℂ} {B c : ℝ} {k : ℕ}

structure Sample (P : Finset ℂ) (c : ℝ) : Prop where
  nonempty : P.Nonempty
  regular : Regular P
  iso : Isotropic P
  no : ¬ Chief P 2
  cost : ((lines P).card : ℝ) ≤ c*P.card

theorem bounded_class (hc : c < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ P, Sample P c → ∀ x ∈ P, ‖x‖ ≤ B := by
  obtain ⟨a,ha,ha'⟩ := choose_cap hc
  have ha₀ : 0 < a := by omega
  refine ⟨33*(a:ℝ)^2,by positivity,?_⟩
  intro P hP
  exact Escape28.radius hP.regular.gen hP.iso ha
    (hP.cost.trans (mul_le_mul_of_nonneg_right ha'.le (by positivity)))

theorem class_limit (hc : c < 2) (he : ∀ i, Sample (S i) c) (hn : ∀ i, i ≤ (S i).card) :
    ∃ (φ : ℕ → ℕ) (μ Λ : Measure ℂ) (B : ℝ), StrictMono φ ∧ Limit (S ∘ φ) μ Λ B c := by
  obtain ⟨B,_,hh⟩ := bounded_class hc
  obtain ⟨φ,μ,Λ,hφ,hl⟩ := normalized (fun i => (he i).nonempty)
    (tendsto_atTop_mono hn tendsto_id) (fun i => (he i).regular) (fun i => (he i).iso)
    (fun i => hh _ (he i)) (fun i => (he i).no) (upper (fun i => (he i).cost)) hc
  exact ⟨φ,μ,Λ,B,hφ,hl⟩

def Ultimately (c : ℝ) (Q : Finset ℂ → Prop) : Prop :=
  ∃ N : ℕ, ∀ P : Finset ℂ, Sample P c → N ≤ P.card → Q P

theorem of_limits {Q : Finset ℂ → Prop} (hc : c < 2)
    (hq : ∀ S μ Λ B, Limit S μ Λ B c → (∀ i, Sample (S i) c) → ∀ᶠ i in atTop, Q (S i)) :
    Ultimately c Q := by
  unfold Ultimately
  by_contra! hh
  choose P hp hn hfail using hh
  obtain ⟨φ,μ,Λ,B,_,h⟩ := class_limit hc hp hn
  obtain ⟨i,hi⟩ := (hq _ _ _ _ h (fun i => hp (φ i))).exists
  exact hfail (φ i) hi

theorem uniform_sparse (hc : c < 2) (hk : 0 < k) :
    ∃ s : ℝ, 0 < s ∧ Ultimately c (fun P => Sparse P s (P.card/k)) := by
  unfold Ultimately
  by_contra! hh
  choose P hp hn hfail using fun i : ℕ => hh (Real.exp (-(i:ℝ))) (Real.exp_pos _) i
  obtain ⟨φ,μ,Λ,B,hφ,h⟩ := class_limit hc hp hn
  obtain ⟨s,hs,hsparse⟩ := h.sparse hk
  have hz : Tendsto (fun i => Real.exp (-(φ i:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  obtain ⟨i,hsi,hsmall⟩ := (hsparse.and (hz.eventually_lt_const hs)).exists
  exact hfail (φ i) (hsi.mono hsmall.le)

structure Uniform (c B q : ℝ) (a : ℕ) : Prop where
  positive : 0 < B
  two : 2 ≤ a
  pos : 0 < q
  tiny : 16*q ≤ 1
  bound : Ultimately c (fun P => Slack P B a q ∧ Sparse P q (P.card/(8*a)))

theorem uniform (hc : c < 2) : ∃ B q a, Uniform c B q a := by
  obtain ⟨R,hR,hB⟩ := bounded_class hc
  let D := R+R
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨a,ha,hgap⟩ := gap_constant hc D
  have ha' : 0 < a := by omega
  obtain ⟨r,hr,N,hs⟩ := uniform_sparse hc (show 0 < 8*a by positivity)
  obtain ⟨C,hC,hr',hw,hq⟩ := scale_constants ha hr D
  refine ⟨D,Real.exp (-(C:ℝ)),a,hD,ha,Real.exp_pos _,hC,N,?_⟩
  intro P hp hn
  refine ⟨⟨hp.regular.gen,card_pos.mpr hp.nonempty,hp.iso,ha,?_,hw,hq,?_⟩,
    (hs P hp hn).mono hr'⟩
  · exact fun x hx y hy => norm_sub_le_of_le (hB _ hp _ hx) (hB _ hp _ hy)
  rw [← card_lines]
  exact hp.cost.trans (mul_le_mul_of_nonneg_right hgap.le (by positivity))

theorem Uniform.along {q : ℝ} {a : ℕ} {μ Λ : Measure ℂ} {R : ℝ}
    (hu : Uniform c B q a) (h : Limit S μ Λ R c) (he : ∀ i, Sample (S i) c) :
    ∀ᶠ i in atTop, Slack (S i) B a q ∧ Sparse (S i) q ((S i).card/(8*a)) := by
  obtain ⟨N,hN⟩ := hu.bound
  filter_upwards [h.size.eventually (eventually_ge_atTop N)] with i hi
  exact hN _ (he i) hi

end Directions.BandGap.Escape28.Power28

