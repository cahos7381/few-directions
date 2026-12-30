/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdCount
/-!
# Five elliptic families at three savings over fields of order bound six
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


theorem Border.compatible (o : Border P a g h k) (hp : Over K P) (hn : 5≤P.card) :
    Compatible K h g := by
  obtain ⟨u,hs⟩ := (real_parts o.unit hp hn).system o.unit (by omega)
  have hk := o.length
  have hh := o.frame.pos
  have h₁ := unit_ne (o.frame.coord_unit 1)
  have h₂ := unit_ne (o.frame.coord_unit 2)
  have hx : a*g^1∈P := o.full 1 (by omega) (by omega) ((mem_layer hh h₁).mpr rfl)
  have hy : a*g^2∈P := o.full 2 (by omega) (by omega) ((mem_layer hh h₂).mpr rfl)
  refine ⟨u,hs.nonzero,hs.square,?_,?_⟩
  · have he := hs.ratio _ hy _ hx
    rwa [show a*g^2=a*g^1*g by ring,mul_div_cancel_left₀ _ h₁] at he
  intro w hw
  have hm : w*(a*g^1)∈P := o.full 1 (by omega) (by omega) ((mem_layer hh h₁).mpr
    (by rw [mul_pow,(mem_roots hh).mp hw,one_mul]))
  have := hs.ratio _ hm _ hx
  rwa [mul_div_cancel_right₀ _ h₁] at this

theorem triangle (hu : UnitSet P) (hn : P.card=3) : (products P).card=3 := by
  have hl := small_three hu hn.ge
  obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp hn
  have hs : products {x,y,z} ⊆ {x*y,x*z,y*z} := by
    intro v hv
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := (mem_products hu).mp hv
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | contradiction | simp [mul_comm]
  have := card_le_card hs
  have := card_insert_le (x*y) {x*z,y*z}
  have := card_insert_le (x*z) {y*z}
  have := card_singleton (y*z)
  omega

structure End (h n m : ℕ) : Prop extends Stats h n m where
  pos : 0<n
  triple : n=3 → m=3
  four : n=4 → 4≤m

theorem from_tip (ha : ‖a‖=1) (hh : 0<h) (he : (tip P a h).Nonempty) :
    End h (tip P a h).card (products (tip P a h)).card := by
  have hs : tip P a h⊆Directions.layer h a := inter_subset_right
  have hu : UnitSet (tip P a h) := fun _ hx => layer_unit hh ha (hs hx)
  refine ⟨stats ha hh hs,card_pos.mpr he,triangle hu,?_⟩
  intro h
  by_contra! h'
  have := four_of_symmetric hu h (symmetric_of_four hu h h'.le)
  omega

/-- The two endpoint populations suffice. -/
def Allowed (h n m : ℕ) : Prop :=
  h=1 ∨ (h=2 ∧ n+m=3) ∨ (h=3 ∧ 2≤n ∧ 2≤m) ∨ (h=4 ∧ n+m=7) ∨
    (h=6 ∧ ((n=3 ∧ m=6) ∨ (n=6 ∧ m=3)))

theorem allowed_iff (ha : End h n i) (hb : End h m j) (ho : Odd (k*h+n+m))
    (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6) :
    h+i+j+3=2*n+2*m ↔ Allowed h n m := by
  obtain ⟨⟨_,_,_,_,_⟩,_,_,_⟩ := ha
  obtain ⟨⟨_,_,_,_,_⟩,_,_,_⟩ := hb
  rw [Nat.odd_iff] at ho
  unfold Allowed
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega

theorem Border.iff (o : Border P a g h k) (ho : Odd P.card)
    (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6) :
    (codes P).card+3=2*P.card ↔
      Allowed h (tip P a h).card (tip P (a*g^(k+1)) h).card := by
  rw [o.population] at ho
  exact o.test.trans (allowed_iff (from_tip o.frame.anchor o.frame.pos o.first)
    (from_tip (o.frame.coord_unit _) o.frame.pos o.last) ho hh)

/-- A geometric description using no direction count in the conclusion. -/
def Elliptic (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ a g h k, Border P a g h k ∧ Compatible K h g ∧
    Allowed h (tip P a h).card (tip P (a*g^(k+1)) h).card

theorem ellipse (hb : OrderBound K 6) (hn : 25≤P.card) (ho : Odd P.card) :
    (UnitSet P ∧ Over K P ∧ (codes P).card+3=2*P.card) ↔ Elliptic K P := by
  constructor
  · rintro ⟨hu,hp,he⟩
    obtain ⟨t,ht⟩ := thin hu hp (by omega) hb
    obtain ⟨a,g,h,k,o⟩ := cover ht hn ho he
    have hc := o.compatible hp (by omega)
    exact ⟨_,_,_,_,o,hc,(o.iff ho (hc.orders hb o.frame.pos)).mp he⟩
  rintro ⟨a,g,h,k,o,hc,hh⟩
  exact ⟨o.unit,hc.over (unit_ne o.frame.anchor) o.sub,
    (o.iff ho (hc.orders hb o.frame.pos)).mpr hh⟩

end Directions.BandGap.Lift.Drop.Gram.Three
