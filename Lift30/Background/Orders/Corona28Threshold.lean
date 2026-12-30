module

public import Lift30.Background.Orders.Corona28Track

/-!
# Two sharp thresholds for a fixed number t of rational-angle classes

The first ratio is 2−1/t. Equality fills all t polygons. The first time
the direction support itself can have holes is at 2−1/(2t−1).
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P : Finset ℂ} {h t n m : ℕ} {e : ℝ}

namespace Common

variable (o : Common P h)
include o

theorem bounds :
    P.card ≤ classes P*h ∧
    classes P*h+P.card ≤ (P*P).card+h ∧
    (P*P).card+h ≤ 2*(classes P*h) := by
  have hl := o.completion_limit
  have hu := card_le_card (fill_sub o.pos (P*P))
  rw [o.product_completion_card,Nat.sub_mul,one_mul,mul_assoc] at hl hu
  have hw : h≤classes P*h := Nat.le_mul_of_pos_left h (by have := o.width;omega)
  exact ⟨o.point_limit,by omega,by omega⟩

theorem product_exact :
    fill (P*P) h = P*P ↔ (P*P).card+h = 2*(classes P*h) := by
  have he : (fill (P*P) h).card+h=2*(classes P*h) := by
    rw [o.product_completion_card,Nat.sub_mul,one_mul,mul_assoc]
    have hw : h≤classes P*h := Nat.le_mul_of_pos_left h (by have := o.width;omega)
    omega
  constructor
  · intro he'
    rwa [he'] at he
  intro hn
  symm
  exact eq_of_subset_of_card_le (fill_sub o.pos (P*P)) (by omega)

theorem points_exact : fill P h = P ↔ P.card=classes P*h := by
  constructor
  · intro he
    exact (congrArg Finset.card he.symm).trans o.completion_card
  intro he
  symm
  exact eq_of_subset_of_card_le (fill_sub o.pos P) (by rw [o.completion_card,he])

theorem sparse (hn : fill (P*P) h ≠ P*P)
    (he : e∈P.image phase) (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    2*(cell P e).card≤h := by
  by_contra! hc
  have h := (o.orbit e he).full_card (o.orbit e he) (cell_unit o.unit _) (cell_unit o.unit _)
    o.pos (cell_nonempty.mpr he) (cell_nonempty.mpr he) (by omega)
  have hl := o.product_limit he hmin
  exact hn (eq_of_subset_of_card_le (fill_sub o.pos (P*P)) (by omega)).symm

theorem complete_iff :
    fill (P*P) h = P*P ↔ 2*(classes P*h)<2*P.card+h := by
  constructor
  · intro he
    have := o.product_exact.mp he
    have := o.small
    omega
  intro hw
  by_contra hn
  obtain ⟨e,he,hmin⟩ := o.least
  have := o.sparse hn he hmin
  have := o.cell_limit he
  omega

omit o in
private theorem lower_arith (ht : 2≤t) (ha : n≤t*h)
    (hb : t*h+n≤m+h) :
    (2*t-1)*n ≤ t*m ∧ ((2*t-1)*n=t*m → n=t*h) := by
  rw [Nat.sub_mul,one_mul,mul_assoc]
  have h₁ := Nat.mul_le_mul_left t hb
  have h₂ := Nat.mul_le_mul_left (t-1) ha
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at h₂
  have h₃ : n≤t*n := Nat.le_mul_of_pos_left n (by omega)
  have h₄ : t*h≤t*(t*h) := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_add,mul_add] at h₁
  refine ⟨by omega,?_⟩
  intro he
  by_contra hn
  have hc := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne ha hn) (show 0<t-1 by omega)
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at hc
  omega

theorem lower : (2*classes P-1)*P.card ≤ classes P*(P*P).card :=
  (lower_arith o.width o.bounds.1 o.bounds.2.1).1

theorem first_eq :
    (2*classes P-1)*P.card = classes P*(P*P).card ↔ fill P h = P := by
  rw [o.points_exact]
  constructor
  · exact (lower_arith o.width o.bounds.1 o.bounds.2.1).2
  intro he
  have hc := o.bounds
  have hp : (P*P).card=(2*classes P-1)*h := by
    rw [Nat.sub_mul,one_mul,mul_assoc]
    omega
  rw [he,hp]
  ring

omit o in
private theorem second_arith (ht : 2≤t) (ha : 2*n+h≤2*(t*h))
    (hb : t*h+n≤m+h) :
    (4*t-3)*n ≤ (2*t-1)*m ∧
    ((4*t-3)*n = (2*t-1)*m ↔ 2*n+h=2*(t*h) ∧ t*h+n=m+h) := by
  have ht' : 0<t-1 := by omega
  have ht'' : 0<2*t-1 := by omega
  have h₁ := Nat.mul_le_mul_left (2*t-1) hb
  have h₂ := Nat.mul_le_mul_left (t-1) ha
  have hid : (2*t-1)*m + ((2*t-1)*(t*h+n)+(t-1)*(2*n+h)) =
      (4*t-3)*n + ((2*t-1)*(m+h)+(t-1)*(2*(t*h))) := by
    have e₁ : 2*t-1+1=2*t := by omega
    have e₂ : 4*t-3+3=4*t := by omega
    have e₃ : t-1+1=t := by omega
    linear_combination (t*h+n)*e₁ - h*e₁ - n*e₂ + (2*n+h)*e₃ - (2*(t*h))*e₃
  constructor
  · omega
  constructor
  · intro he
    constructor
    · exact le_antisymm ha (le_of_not_gt fun hlt => by
        have := Nat.mul_lt_mul_of_pos_left hlt ht'
        omega)
    exact le_antisymm hb (le_of_not_gt fun hlt => by
      have := Nat.mul_lt_mul_of_pos_left hlt ht''
      omega)
  rintro ⟨he,he'⟩
  rw [he,he'] at hid
  omega

theorem second (hn : fill (P*P) h ≠ P*P) :
    (4*classes P-3)*P.card ≤ (2*classes P-1)*(P*P).card :=
  (second_arith o.width (le_of_not_gt (mt o.complete_iff.mpr hn)) o.bounds.2.1).1

theorem second_eq (hn : fill (P*P) h ≠ P*P) :
    (4*classes P-3)*P.card = (2*classes P-1)*(P*P).card ↔
    2*P.card+h=2*(classes P*h) ∧ classes P*h+P.card=(P*P).card+h :=
  (second_arith o.width (le_of_not_gt (mt o.complete_iff.mpr hn)) o.bounds.2.1).2

end Common

end Directions.Corona
