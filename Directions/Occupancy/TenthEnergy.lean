module

public import Directions.Occupancy.TenthMass

/-!
# From the weighted sweep to the energy of all matching records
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

variable {D : Finset ℝ} {P S O X : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

variable {a : Scene S P D} {b : Table I R n q}

open Table

structure Size (r n q H K : ℕ) : Prop where
  hp : 0 < H
  kp : 0 < K
  cap : H^2 ≤ r
  narrow : 4*H^4 ≤ K^5
  short : 432*H*r ≤ K^5
  columns : n*K^9 ≤ 512*r^4
  upper : K^5 ≤ r^2
  loss : K^5*q ≤ 200*H*r^2

namespace Pull

variable (p : Pull a b E O Q A H) {K : ℕ}

include p

theorem low (hs : Size I.card O.card q H K) :
    K^5 * (∑ e ∈ light a I Q E H, b.mult e * b.hits e) ≤ 5*10^12*I.card^4 := by
  let L := light a I Q E H
  have h : Sweep.Family L O Q A (width a b Q) b.mult (copies a I Q) (K^5) := by
    refine ⟨a.sep.mono (coe_subset.mpr p.set),fun _ he => p.nz _ (light_sub he),
      fun _ he => p.sub _ (light_sub he),fun _ he => p.zero _ (light_sub he),
      ?_,?_,?_,fun e _ => price a b Q e,fun _ he _ hx hc => p.five light_sub he hx hc,fun _ he => p.cost_near he hs.hp hs.narrow hs.short⟩
    · intro e _
      unfold width copies
      omega
    · intro e _
      unfold copies
      omega
    exact fun _ _ => (charge_ge _).trans (Nat.le_add_left ..)
  have hu := h.incidence hs.kp
  have h₁ : (∑ e ∈ L, b.mult e * b.hits e) ≤ ∑ e ∈ L, b.mult e * (A e).card :=
    sum_le_sum fun _ he => Nat.mul_le_mul_left _ (p.cover _ (light_sub he))
  have h₂ := Nat.pow_le_pow_left (p.cost_sum hs.cap) 2
  have h₃ := Nat.pow_le_pow_left hs.upper 2
  change K^5 * (∑ e ∈ L, b.mult e * b.hits e) ≤ _
  apply (Nat.mul_le_mul_left _ h₁).trans
  apply hu.trans
  unfold L
  linarith only [hs.columns,h₂,h₃,Nat.zero_le (I.card^4)]

theorem high (hs : Size I.card O.card q H K) :
    K^5 * (∑ e ∈ E \ light a I Q E H, b.mult e * b.hits e) ≤ 3200*I.card^4 := by
  have hx (e) (he : e ∈ E \ light a I Q E H) :
      H*(b.mult e*b.hits e) ≤ q*copies a I Q e := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have hh : H^2 ≤ copies a I Q e := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨he,h.le⟩))
    have hm := (b.event.mp (p.events he)).2.2.2.2
    rw [←mul_assoc,mul_comm q]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left H hm.le).trans ((pow_two _).ge.trans hh))
      (b.event_bounded (p.events he))
  have hy := sum_le_sum hx
  rw [←mul_sum,←mul_sum] at hy
  have hz := hy.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans p.copies_sum))
  apply Nat.le_of_mul_le_mul_left _ hs.hp
  linarith only [Nat.mul_le_mul_left (K^5) hz,Nat.mul_le_mul_right (16*I.card^2) hs.loss]

theorem estimate (hs : Size I.card O.card q H K) :
    K^5 * (∑ e ∈ E, b.mult e * b.hits e) ≤ (5*10^12+3200)*I.card^4 := by
  rw [←sum_sdiff (light_sub (a := a) (I := I) (Q := Q) (H := H)),mul_add,add_mul]
  conv_rhs => rw [add_comm]
  exact Nat.add_le_add (p.high hs) (p.low hs)

end Pull

end Scene


namespace Scene

variable {K : ℕ}

theorem record_energy (a : Scene S P D)
    (b : Table I (fun i => a.row (B i) L i) n q)
    (ho : O ⊆ P) (hi : ∀ i ∈ I, i+2 < S.card)
    (hb : ∀ i ∈ I, B i ⊆ O) (hc : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p)
    (hv : b.view = look D L) (hs : Size I.card O.card q H K) :
    K^5*b.energy (b.band 1 H) ≤ 6*10^12*I.card^4 := by
  let F := (b.events H).filter fun e => 2 ≤ b.hits e
  have hf : F ⊆ b.events H := filter_subset ..
  obtain ⟨Q,A,p⟩ := a.pullback b ho hi hb hc hv hf (fun _ he => (mem_filter.mp he).2)
  have ht (e) (he : e ∈ b.events H \ F) : b.mult e * b.hits e ≤ b.mult e := by
    have h : ¬ 2 ≤ b.hits e := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩)
    exact (Nat.mul_le_mul_left (b.mult e) (show b.hits e ≤ 1 by omega)).trans (mul_one _).le
  have hu := (sum_le_sum ht).trans (b.total_mult sdiff_subset)
  rw [b.event_cost,←sum_sdiff hf]
  linarith only [p.estimate hs,Nat.mul_le_mul_left (K^5) hu,
    Nat.mul_le_mul_right (2*I.card^2) hs.upper,Nat.zero_le (I.card^4)]

theorem sweep (a : Scene S P D) (ho : O ⊆ P) (hi : ∀ i ∈ I, i+2 < S.card)
    (ht : Set.InjOn (fun i => (a.shape i).t) ↑I)
    (hb : ∀ i ∈ I, B i ⊆ O) (hc : ∀ i ∈ I, ∀ p ∈ B i, Loose.Clean a.g i p)
    (hu : a.Safe I B q) (hs : Size I.card O.card q H K) (hl : 0 < L) :
    ∃ w, H^2*(∑ i ∈ I, (a.row (B i) L i).card) ≤ H^2*w + 290*q*I.card^2 ∧
      K^5*w^2 ≤ D.card*(L*L)*(K^5*I.card*O.card + 6*10^12*I.card^4) := by
  obtain ⟨b,hv⟩ := a.table_with_view hi ht (fun i h => (hb i h).trans ho)
    (fun i h => card_le_card (hb i h)) hu hc L
  have he := a.record_energy b ho hi hb hc hv hs
  refine ⟨_,b.removal hs.hp hs.cap,?_⟩
  have hh := b.box_bound H (fun i h => a.row_sub ((hb _ h).trans ho) (hi _ h) hl)
  simp only [box,card_product,card_range] at hh
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_left_comm,mul_add,←mul_assoc (K^5) I.card]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)

end Scene

end Views

end Directions
