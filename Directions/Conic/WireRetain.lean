module

public import Directions.Conic.WireTieCost

/-!
# Keeping many edges with bounded variation, depth and multiplicity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}
variable {v₀ v₁ : Slot P r} {D Z : Finset (Slot P r)} {L : ℕ}

namespace Board
variable (G : Board P)

def bill (U : Finset (Path P r)) (T : ℕ) (v : Slot P r) :=
  T*(rivals U v).card + G.ties U v + G.change U v

def keep (U : Finset (Path P r)) (T : ℕ) :=
  (sites U).filter fun v => G.bill U T v ≤ 2000*T^2

theorem bill_le (hP : Regular P) (H : Pack U T) (hn : P.card≤2*T*r)
    (hm : (slopeSet P).card≤2*P.card) :
    (∑ v∈sites U,G.bill U T v)≤1000*T^2*(sites U).card := by
  simp only [bill,sum_add_distrib,←mul_sum,sites_card]
  have hm' := hm.trans (Nat.mul_le_mul_left 2 hn)
  have hr := Nat.mul_le_mul_left T ((rival_total hP H).trans
    (Nat.mul_le_mul_right U.card (Nat.mul_le_mul_left 42 hm')))
  have hu : U.card≤4*T^2*r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r by have := H.pos;omega)
    exact (H.size hP).trans ((Nat.pow_le_pow_left hn 2).trans_eq (by ring))
  have ht := G.ties_le hP H
  have hc := G.change_le hP U
  linarith only [hr,ht,hc,Nat.mul_le_mul_left U.card hu,Nat.zero_le (T^2*(U.card*r))]

theorem keep_large (hP : Regular P) (H : Pack U T) (hn : P.card≤2*T*r)
    (hm : (slopeSet P).card≤2*P.card) (ht : 0<T) :
    P.card^2≤544*(G.keep U T).card := by
  let D := (sites U).filter fun v => ¬G.bill U T v ≤ 2000*T^2
  have hu : 2000*T^2*D.card≤1000*T^2*(sites U).card := by
    apply le_trans _ (G.bill_le hP H hn hm)
    apply le_trans _ (sum_le_sum_of_subset (show D⊆sites U from filter_subset ..))
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun v hv => (lt_of_not_ge (mem_filter.mp hv).2).le
  have hd : 2*D.card≤(sites U).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<1000*T^2 by positivity)
    linarith only [hu]
  have he : (G.keep U T).card + D.card = (sites U).card :=
    card_filter_add_card_filter_not (fun v => G.bill U T v ≤ 2000*T^2)
  have hx := H.large
  rw [←sites_card] at hx
  omega

theorem keep_le (hP : Regular P) (H : Pack U T) (ht : 0<T) (e : ℂ × ℂ) :
    ((G.keep U T).filter fun v => link v=e).card≤2001*T := by
  rw [show 2001*T=2000*T+T by ring]
  apply multiplicity hP H (filter_subset ..)
  intro v hv
  apply Nat.le_of_mul_le_mul_left _ ht
  have hs : G.bill U T v≤2000*T^2 := (mem_filter.mp hv).2
  unfold bill at hs
  exact le_trans (by omega : T*(rivals U v).card ≤ 2000*T^2) (by exact le_of_eq (by ring))

theorem good (hv : v₀∈G.keep U T) :
    v₀∈sites U ∧ G.ties U v₀ + G.change U v₀≤2000*T^2 := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  unfold bill at hb
  exact ⟨ha,by omega⟩

end Board

end Wiring

end Directions
