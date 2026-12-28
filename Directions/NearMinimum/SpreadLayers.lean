module

public import Directions.NearMinimum.SpreadMass
public import Directions.Occupancy.RichRate

/-!
# Summation of repeated records over all incidence scales
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

open Rich
namespace Chart
variable (a : Chart P I) (b : Table I (a.row U) n q)
    (hb : b.view = a.view) (ha : a.Clean U) (ho : O ⊆ P) (hsub : ∀ i ∈ I, U i ⊆ O)
    (hevents : E ⊆ b.events H)
include hb ha ho hsub hevents

variable (sz : Estimate s α β c) (hs : Scale s α β c O.card q I.card H J)
include sz hs

theorem one_level (hk : 0<k) (hv : k≤N) (hu : N^5*J ≤ 32*q) (hq : k^5*J ≤ q) :
    let x := ∑ e ∈ top b E J k, b.mult e
    k*(k^5*J*x) ≤ 10000*J*I.card^2 ∨ N*(k^5*J*x) ≤ 4*k*(10000*J*I.card^2) := by
  have hr := hs.large
  have hj := hs.min
  have ht : J ≤ k^5*J := Nat.le_mul_of_pos_left _ (pow_pos hk _)
  have hF : top b E J k ⊆ E := filter_subset ..
  have hn : ∀ e ∈ top b E J k, 10 ≤ b.hits e := fun _ h =>
    (hj.trans (hr.trans ht)).trans (mem_filter.mp h).2
  obtain ⟨G,g⟩ := a.traces b hb ha ho hsub (hF.trans hevents)
    (fun e h => le_trans (by decide : 5 ≤ 10) (hn e h))
  have hm := g.projected hs.cap
  have hx (X) (h : X ∈ (top b E J k).image fun e => G e ∩ O) : trace O X ∧ k^5*J ≤ 2*X.card := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact ⟨g.restrict he,((mem_filter.mp he).2.trans (g.cover _ he)).trans (by omega)⟩
  have hz := sz O _ _ (a.sep.mono (coe_subset.mpr ho)) (hr.trans ht)
    ((Nat.pow_le_pow_left hq 2).trans hs.high) hx
  rcases hz with h|h
  · exact Or.inl (main_rate hk (by omega) hm (absorption hs.pow hs.exp (by omega) ht (h.trans hs.main)))
  exact Or.inr (other_rate hv hu hm h hs.rest)


theorem layer_bound : bill b E J 1 ≤ 320*(10000*J*I.card^2) := by
  obtain ⟨N,hv,hq,hu⟩ := endpoint q (by have := hs.large;have := hs.min;omega : 0<J)
  apply sum_layers hv
  · intro k hk
    have he : top b E J k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hl⟩ := mem_filter.mp he
      exact hq.not_ge (((Nat.mul_le_mul_right J (Nat.pow_le_pow_left hk 5)).trans hl).trans
        (b.event_bounded (hevents he)))
    rw [bill,he,sum_empty]
  intro k hk hk'
  by_cases hn : k^5*J ≤ q
  · have hj : J≤q := (Nat.le_mul_of_pos_left _ (pow_pos hk 5)).trans hn
    have hl := one_level a b hb ha ho hsub hevents sz hs hk hk'.le (hu hj) hn
    apply cost_split hl
    have hsub : top b E J (2*k) ⊆ top b E J k := by
      intro e he
      obtain ⟨he,hx⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he,(Nat.mul_le_mul_right J (Nat.pow_le_pow_left (by omega) _)).trans hx⟩
    unfold bill
    rw [←sum_sdiff hsub,add_comm]
    apply Nat.add_le_add_left
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show top b E J k \ top b E J (2*k) ⊆ top b E J k from sdiff_subset))
    apply sum_le_sum
    intro e he
    obtain ⟨he,hx⟩ := mem_sdiff.mp he
    have hb : b.hits e < (2*k)^5*J := lt_of_not_ge (fun h =>
      hx (mem_filter.mpr ⟨(mem_filter.mp he).1,h⟩))
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hb.le
  have he : top b E J k = ∅ := eq_empty_of_forall_notMem fun _ h =>
    hn ((mem_filter.mp h).2.trans (b.event_bounded (hevents (mem_filter.mp h).1)))
  rw [bill,he,sum_empty,mul_zero]
  exact Nat.zero_le _


omit hevents in
theorem energy : b.energy (b.band 1 H) ≤ 3200002*J*I.card^2 := by
  let F := (b.events H).filter fun e => J ≤ b.hits e
  have hf : F ⊆ b.events H := filter_subset ..
  have ht (e) (he : e ∈ b.events H \ F) : b.mult e * b.hits e ≤ b.mult e*J := by
    have h : ¬ J ≤ b.hits e := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩)
    exact Nat.mul_le_mul_left (b.mult e) (show b.hits e ≤ J by omega)
  have hu := sum_le_sum ht
  rw [←sum_mul] at hu
  have hu := hu.trans (Nat.mul_le_mul_right J (b.total_mult sdiff_subset))
  rw [b.event_cost,←sum_sdiff hf]
  have hl := layer_bound a b hb ha ho hsub hf sz hs
  have htop : top b F J 1 = F := filter_true_of_mem (by
    intro e he
    simpa only [one_pow,one_mul] using (mem_filter.mp he).2)
  rw [bill,htop] at hl
  linarith only [hl,hu]


end Chart

end Spread

end Views

end Directions
