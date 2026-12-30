module

public import Addenda.Asymptotics.Power28Angular

/-!
# One common sequence of retained directions for any diverging constant
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Filter MeasureTheory
open scoped Topology

variable {P S : Finset ℂ} {M η : ℝ} {H k b : ℕ}

def loss (P S : Finset ℂ) := (visits P (codes P \ S)).card

theorem optimizer (P : Finset ℂ) (H : ℕ) (M η : ℝ) :
    ∃ S, S ⊆ codes P ∧ ∀ T, Angular P T H M η → Angular P S H M η ∧ loss P S ≤ loss P T := by
  let V := (codes P).powerset.filter fun T => Angular P T H M η
  rcases V.eq_empty_or_nonempty with hv|hv
  · refine ⟨∅,empty_subset _,?_⟩
    intro T h
    have ht : T ∈ V := mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩
    rw [hv] at ht
    exact (notMem_empty _ ht).elim
  obtain ⟨S,hS,hs⟩ := exists_min_image V (loss P) hv
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  exact ⟨S,mem_powerset.mp h₁,fun T ht =>
    ⟨h₂,hs _ (mem_filter.mpr ⟨mem_powerset.mpr ht.sub,ht⟩)⟩⟩

theorem lost_popular (hp : 0 < P.card) (h : (k*b)*loss P S ≤ P.card^2) :
    k*(popular P b \ S).card ≤ P.card := by
  have hsub : popular P b \ S ⊆ codes P \ S := sdiff_subset_sdiff
    (filter_subset _ _) Subset.rfl
  have hcard : (visits P (popular P b \ S)).card ≤ loss P S := by
    apply card_le_card
    intro e he
    obtain ⟨he,hf⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,hsub hf⟩
  have hh := popular_cost (show popular P b \ S ⊆ popular P b from sdiff_subset)
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [Nat.mul_le_mul_left k hh, Nat.mul_le_mul_left (k*b) hcard,h]

end Directions.BandGap.Escape28.Power28

namespace Directions.BandGap.Escape28

open MeasureTheory Filter Power28
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

/-- On a fixed limit, one subset carries all but a vanishing fraction of
ordered edges and loses a vanishing fraction of all labels that have a
fixed positive relative number of endpoints. The bound on its angular
power and local multiplicity may diverge as slowly as prescribed. -/
theorem Limit.angle_trim (h : Limit P μ Λ B c) (hc : c < 2) :
    ∃ H : ℕ, 0 < H ∧ ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ → ℝ,
      Tendsto M atTop atTop → ∃ S : ℕ → Finset ℂ,
        (∀ i, S i ⊆ codes (P i)) ∧ (∀ᶠ i in atTop, Angular (P i) (S i) H (M i) η) ∧
        (∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, k*Power28.loss (P i) (S i) ≤ (P i).card^2) ∧
        ∀ b k : ℕ, 0 < b → 0 < k → ∀ᶠ i in atTop,
          k*(popular (P i) b \ S i).card ≤ (P i).card := by
  obtain ⟨H,hH,η,hη,hpow⟩ := h.angle_power hc
  refine ⟨H,hH,η,hη,?_⟩
  intro M hM
  choose S hs hopt using fun i => optimizer (P i) H (M i) η
  have hg (k : ℕ) (hk : 0 < k) : ∀ᶠ i in atTop, Angular (P i) (S i) H (M i) η ∧
      k*Power28.loss (P i) (S i) ≤ (P i).card^2 := by
    obtain ⟨C,_,hc⟩ := hpow k hk
    filter_upwards [hc,hM.eventually (eventually_ge_atTop C)] with i hi hci
    obtain ⟨T,ht,hcost⟩ := hi
    obtain ⟨ha,hb⟩ := hopt i T (ht.mono hci)
    exact ⟨ha,(Nat.mul_le_mul_left _ hb).trans hcost⟩
  refine ⟨S,hs,(hg 1 (by decide)).mono (fun _ h => h.1),
    fun k hk => (hg k hk).mono (fun _ h => h.2),?_⟩
  intro b k hb hk
  filter_upwards [hg (k*b) (by positivity)] with i hi
  exact lost_popular (card_pos.mpr (h.nonempty i)) hi.2

end Directions.BandGap.Escape28

