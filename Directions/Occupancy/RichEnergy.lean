module

public import Directions.Occupancy.RichRate

/-!
# The weighted direction energy from an unweighted input
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


open Scene Scene.Pull Table
variable {G : ℕ × ℂ → Finset ℂ}
theorem record_energy (a : Scene S P D)
    (b : Table I (fun i => a.row (B i) L i) n q)
    (ho : O ⊆ P) (hi : ∀ i ∈ I, i+2 < S.card)
    (hb : ∀ i ∈ I, B i ⊆ O) (hc : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p)
    (hv : b.view = look D L) (sz : Estimate s α β c)
    (hs : Scale s α β c O.card q I.card H J) :
    b.energy (b.band 1 H) ≤ 3200002*J*I.card^2 := by
  let F := (b.events H).filter fun e => J ≤ b.hits e
  have hf : F ⊆ b.events H := filter_subset ..
  obtain ⟨Q,A,p⟩ := a.pullback b ho hi hb hc hv hf (fun _ he => le_trans (by have := hs.min;have := hs.large;omega : 2 ≤ J) (mem_filter.mp he).2)
  have ht (e) (he : e ∈ b.events H \ F) : b.mult e * b.hits e ≤ b.mult e*J := by
    have h : ¬ J ≤ b.hits e := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩)
    exact Nat.mul_le_mul_left (b.mult e) (show b.hits e ≤ J by omega)
  have hu := sum_le_sum ht
  rw [←sum_mul] at hu
  have hu := hu.trans (Nat.mul_le_mul_right J (b.total_mult sdiff_subset))
  rw [b.event_cost,←sum_sdiff hf]
  have hl := layers p sz hs
  have htop : top b F J 1 = F := filter_true_of_mem (by
    intro e he
    simpa only [one_pow,one_mul] using (mem_filter.mp he).2)
  rw [bill,htop] at hl
  linarith only [hl,hu]

theorem sweep (a : Scene S P D) (ho : O ⊆ P) (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I)
    (hb : ∀ i ∈ I, B i ⊆ O) (hc : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p)
    (hu : a.Safe I B q) (sz : Estimate s α β c)
    (hs : Scale s α β c O.card q I.card H J) (hl : 0 < L) :
    ∃ w, H^2*(∑ i ∈ I, (a.row (B i) L i).card) ≤ H^2*w + 290*q*I.card^2 ∧
      w^2 ≤ D.card*(L*L)*(I.card*O.card + 3200002*J*I.card^2) := by
  obtain ⟨b,hv⟩ := a.table_with_view hi ht (fun i h => (hb i h).trans ho)
    (fun i h => card_le_card (hb i h)) hu hc L
  have he := record_energy a b ho hi hb hc hv sz hs
  refine ⟨_,b.removal hs.pos hs.cap,?_⟩
  have hh := b.box_bound H (fun i h => a.row_sub ((hb _ h).trans ho) (hi _ h) hl)
  simp only [box,card_product,card_range] at hh
  apply hh.trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)


end Rich

end Views

end Directions
