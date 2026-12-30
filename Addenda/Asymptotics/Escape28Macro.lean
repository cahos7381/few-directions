module

public import Addenda.Asymptotics.Escape28Calm

/-!
# A positive fraction of slope gaps escape the positive integers

For a bounded no-chief configuration with at most Dn directions, consider
any interval of ranked slopes supporting a positive fraction of the long
pairs. No scale up to order n makes almost all of its successive gaps
arbitrarily close to the positive integers, even with no bound on their size.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {B D q : ℕ}

theorem dispersed_gaps_all (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ K N : ℕ, 2 ≤ K ∧ ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ a b : ℕ, b < (slopeSet P).card →
      ∀ E : Finset (ℂ × ℂ), P.card^2 ≤ q*E.card →
        (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧ a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
        ∀ Z : ℕ, P.card ≤ K*(defects (slopeSet P) Z K μ a b).card := by
  let H := 4*q*D
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨T,hT,hs⟩ := sparse_calm hd hb hq (show 0 < speed B q by unfold speed; positivity)
  have hG : 0 < growth B H := by unfold growth; positivity
  obtain ⟨n,h₀⟩ := obstruction hG (tau_pos hb) hT (fun k => width_pos hb (T k))
  obtain ⟨M,N,hr,h₁⟩ := hs n
  let K := 2+8*q*(2*M+1)+M*(n+1)
  let N' := 1+N+16*q*(2*M+1)+H*(2*n)
  have hk : 2 ≤ K := by unfold K; omega
  refine ⟨K,N',hk,fun P hp hP hn hm hc μ hμ hμ' a b hB E hg he Z => ?_⟩
  have hn' : 0 < P.card := by unfold N' at hn; omega
  by_contra! hbad
  obtain ⟨U,hu,hu',hw⟩ := prune hp (fun e h => (he e h).1.mem)
    (a:=a) (b:=b) (q:=q) (M:=M) (fun e h => (he e h).2.2) hB
    (by unfold K; omega) (by unfold N' at hn; omega) hbad
  have he' : E.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hg
    exact (pow_pos hn' 2).not_ge hg)
  let r (e : ℂ × ℂ) := tick P e.1 e.2
  obtain ⟨w,hw₀,hmin⟩ := E.exists_min_image r he'
  obtain ⟨v,hv₀,hmax⟩ := E.exists_max_image r he'
  have hu₀ (e) (h : e ∈ E) : |dir (slopeSet P) (r e)| ≤ B := by
    change |dir (slopeSet P) (rank (slopeSet P) (angle e))| ≤ B
    rw [dir_rank (he e h).1.direction]
    exact (he e h).2.1
  obtain ⟨V,hv,hv',hV⟩ := isolate_calm (M:=M) (q:=q) (E:=U) (a:=r w) (b:=r v) hp
    (fun e h => (he e (hu h)).1.mem) (fun e h => ⟨hmin e (hu h),hmax e (hu h)⟩)
    hb hμ hμ' (hmin v hv₀) (rank_lt (he v hv₀).1.direction)
    (abs_le.mp (hu₀ w hw₀)).1 (abs_le.mp (hu₀ v hv₀)).2 (by unfold N' at hn; omega)
  obtain ⟨A,ha,ha',hA⟩ := h₁ P hp hP (by unfold N' at hn; omega) hm hc μ hμ K Z hk V
    (fun e h => ⟨(he e (hu (hv h))).1,hw e (hv h),hV e h⟩)
  have hdense : P.card^2 ≤ 4*q*A.card := by linarith only [hg,hu',hv',ha']
  have hAU : A ⊆ U := ha.trans hv
  obtain ⟨d,F,hf,hnF,hdF⟩ := choose_row
    (fun e h => (he e (hu (hAU h))).1.mem) hn' hm hdense
  change P.card ≤ H*F.card at hnF
  have hf' : F.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro hh
    rw [hh,mul_zero] at hnF
    exact hn'.not_ge hnF))
  obtain ⟨e,hₑ⟩ := hf'
  have hl : 2*n ≤ F.card :=
    Nat.le_of_mul_le_mul_left (le_trans (by unfold N' at hn; omega) hnF) hH
  have h₂ := (he e (hu (hAU (hf hₑ)))).2.1
  have h₃ := hw e (hAU (hf hₑ))
  rw [hdF e hₑ] at h₂ h₃
  obtain ⟨x,y,hxy⟩ := sample_of_row hp hb hP hμ hμ' hk hr (by unfold K; omega)
    h₂ h₃ (fun f h => (he f (hu (hAU (hf h)))).1) hdF (fun f h => hA f (hf h)) hnF hl ⟨e,hₑ⟩
  exact h₀ x y hxy

theorem dispersed_gaps (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ K N : ℕ, 2 ≤ K ∧ ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ a b : ℕ, b < (slopeSet P).card →
      ∀ E : Finset (ℂ × ℂ), P.card^2 ≤ q*E.card →
        (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧ a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
        P.card ≤ K*(defects (slopeSet P) B K μ a b).card := by
  obtain ⟨K,N,hk,h⟩ := dispersed_gaps_all hd hb hq
  exact ⟨K,N,hk,fun P hp hP hn hm hc μ hμ hμ' a b hr E hg he =>
    h P hp hP hn hm hc μ hμ hμ' a b hr E hg he B⟩

def misses (S : Finset ℝ) (K : ℕ) (μ : ℝ) (a b : ℕ) :=
  (Ico a b).filter fun i => ¬ ∃ z : ℕ, 1 ≤ z ∧
    (K:ℝ)*|μ*(dir S (i+1)-dir S i)-z| ≤ 1

theorem bounded_reduction (S : Finset ℝ) (K : ℕ) (μ : ℝ) (a b : ℕ) :
    ∃ Z, defects S Z K μ a b ⊆ misses S K μ a b := by
  let V := Ico a b \ misses S K μ a b
  have h (i) (hi : i ∈ V) : ∃ z : ℕ, 1 ≤ z ∧ (K:ℝ)*|μ*(dir S (i+1)-dir S i)-z| ≤ 1 := by
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact of_not_not fun he => hj (mem_filter.mpr ⟨hi,he⟩)
  choose! z hz using h
  refine ⟨V.sup z,?_⟩
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  by_contra hh
  have hv : i ∈ V := mem_sdiff.mpr ⟨hi,hh⟩
  exact hj ⟨z i,(hz i hv).1,le_sup (f:=z) hv,(hz i hv).2⟩

end Directions.BandGap.Escape28.Clock

namespace Directions

open BandGap.Escape28.Clock

/-- Quantitative finite obstruction. The alphabet is the set of integers
1 through B. The same K controls the reciprocal tolerance and the positive
fraction of exceptions. The interval endpoints a,b are zero-based ranks.
Both the rank interval and the scaling μ may depend on the point set. -/
theorem jamison_escape_clock {B D q : ℕ} (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ K N : ℕ, 2 ≤ K ∧ ∀ P : Finset ℂ, Wiring.Regular P →
      (∀ x ∈ P, |x.re| ≤ B ∧ |x.im| ≤ B) →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ a b : ℕ, b < (slopeSet P).card →
      ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
        (∀ e ∈ E, 1/(B:ℝ) ≤ e.2.re-e.1.re ∧ |slope e.1 e.2| ≤ B ∧
          a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
        P.card ≤ K*((Ico a b).filter fun i =>
          ¬ ∃ z : ℕ, 1 ≤ z ∧ z ≤ B ∧
            (K:ℝ)*|μ*(dir (slopeSet P) (i+1)-dir (slopeSet P) i)-z| ≤ 1).card := by
  obtain ⟨K,N,hk,h⟩ := dispersed_gaps hd hb hq
  refine ⟨K,N,hk,fun P hp hP hn hm hc μ hμ hμ' a b hr E hs hg he =>
    h P hp hP hn hm hc μ hμ hμ' a b hr E hg (fun e hf => ⟨⟨hs hf,?_⟩,(he e hf).2⟩)⟩
  rw [show 4*τ B = 1/(B:ℝ) by unfold τ; field_simp]
  exact (he e hf).1

/-- No upper bound on the positive integer approximating each gap is needed. -/
theorem jamison_escape_integer_clock {B D q : ℕ} (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ K N : ℕ, 2 ≤ K ∧ ∀ P : Finset ℂ, Wiring.Regular P →
      (∀ x ∈ P, |x.re| ≤ B ∧ |x.im| ≤ B) →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ a b : ℕ, b < (slopeSet P).card →
      ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
        (∀ e ∈ E, 1/(B:ℝ) ≤ e.2.re-e.1.re ∧ |slope e.1 e.2| ≤ B ∧
          a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
        P.card ≤ K*((Ico a b).filter fun i =>
          ¬ ∃ z : ℕ, 1 ≤ z ∧
            (K:ℝ)*|μ*(dir (slopeSet P) (i+1)-dir (slopeSet P) i)-z| ≤ 1).card := by
  obtain ⟨K,N,hk,h⟩ := dispersed_gaps_all hd hb hq
  refine ⟨K,N,hk,fun P hp hP hn hm hc μ hμ hμ' a b hr E hs hg he => ?_⟩
  obtain ⟨Z,hZ⟩ := bounded_reduction (slopeSet P) K μ a b
  apply le_trans _ (Nat.mul_le_mul_left K (card_le_card hZ))
  apply h P hp hP hn hm hc μ hμ hμ' a b hr E hg _ Z
  intro e hf
  refine ⟨⟨hs hf,?_⟩,(he e hf).2⟩
  rw [show 4*τ B = 1/(B:ℝ) by unfold τ; field_simp]
  exact (he e hf).1

end Directions
