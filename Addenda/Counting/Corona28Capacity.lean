module

public import Lift30.Background.Orders.Corona28Inverse

/-!
# The exact size interval for each endpoint root

For a fixed direction support each finite cyclic square root E gives
capacity (t−1)h+|E|. Every size below capacity and above the diagonal
completion threshold is realized. No other obstruction remains.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q E : Finset ℂ} {h t n : ℕ} {a b g x y z : ℂ}

theorem Frame.outside (f : Frame a g h t) :
    (stack a g h t \ layer h a).card=(t-1)*h := by
  rw [card_sdiff_of_subset f.first_sub,f.stack_card,card_layer f.pos (unit_ne f.anchor),
    Nat.sub_mul,one_mul]

theorem Frame.choose (f : Frame a g h t) (hs : E⊆layer h a)
    (hb : (2*t-2)*h+(E*E).card < 2*n) (hn : n≤(t-1)*h+E.card) :
    ∃ Q : Finset ℂ, Q.card=n ∧ Cut Q a g h t ∧ tip Q a h=E := by
  have ht := f.width
  have he := card_le_card hs
  rw [card_layer f.pos (unit_ne f.anchor)] at he
  have hh : h≤(t-1)*h := Nat.le_mul_of_pos_left _ (by omega)
  rw [show 2*t-2=2*(t-1) by omega,mul_assoc] at hb
  have hl : n-E.card ≤ (stack a g h t \ layer h a).card := by
    rw [f.outside]
    omega
  obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq hl
  have hd : Disjoint T E := sdiff_disjoint.mono hT hs
  have hc : (T ∪ E).card=n := by rw [card_union_of_disjoint hd,hT'];omega
  have hs' : T ∪ E ⊆ stack a g h t := union_subset (hT.trans sdiff_subset) (hs.trans f.first_sub)
  have he' : tip (T ∪ E) a h = E := by
    ext z
    rw [tip,mem_inter,mem_union]
    exact ⟨fun hz => hz.1.resolve_left (fun hz' => (mem_sdiff.mp (hT hz')).2 hz.2),
      fun hz => ⟨.inr hz,hs hz⟩⟩
  refine ⟨T ∪ E,hc,(f.budget_iff hs').mpr ?_,he'⟩
  rwa [hc,he',show 2*t-2=2*(t-1) by omega,mul_assoc]

/-- Feasible endpoint roots for the given support and ambient order. -/
def CanHold (P : Finset ℂ) (a : ℂ) (h t n : ℕ) :=
  ∃ z∈roots (2*h), ∃ E⊆layer h (z*a),
    E*E=tip P a h * tip P a h ∧ n≤(t-1)*h+E.card

namespace Cut

variable (c : Cut P a g h t)
include c

theorem capacity :
    (∃ Q : Finset ℂ, Q.card=n ∧ UnitSet Q ∧ (Q*Q).card<2*Q.card ∧ P*P=Q*Q) ↔
      (P*P).card<2*n ∧ CanHold P a h t n := by
  constructor
  · rintro ⟨Q,rfl,hq⟩
    obtain ⟨z,hz,d,he⟩ := (c.inverse Q).mp hq
    have hm := d.point_count
    exact ⟨by rw [hq.2.2];exact d.small,z,hz,tip Q (z*a) h,inter_subset_right,he,by omega⟩
  rintro ⟨hb,z,hz,E,hs,he,hn⟩
  rw [c.product_count,←he] at hb
  obtain ⟨Q,hc,d,ht⟩ := (c.frame.rotate hz).choose hs hb hn
  exact ⟨Q,hc,(c.inverse Q).mpr ⟨z,hz,d,by rw [ht,he]⟩⟩

theorem capacity_codes (hd : Deep P a g h t) :
    (∃ Q : Finset ℂ, Q.card=n ∧ UnitSet Q ∧ (codes Q).card+5≤2*Q.card ∧ codes P=codes Q) ↔
      (codes P).card+5≤2*n ∧ CanHold P a h t n := by
  constructor
  · rintro ⟨Q,rfl,hq⟩
    obtain ⟨z,hz,d,_,he⟩ := (c.inverse_codes hd Q).mp hq
    have hm := d.point_count
    exact ⟨by rw [hq.2.2];exact hq.2.1,z,hz,tip Q (z*a) h,inter_subset_right,he,by omega⟩
  rintro ⟨hb,hs⟩
  have h₀ := codes_le_square c.unit
  have h₁ := c.deep_iff.mp hd
  have he := codes_eq_square c.unit (by omega)
  obtain ⟨Q,hc,hq⟩ := c.capacity.mpr ⟨by omega,hs⟩
  obtain ⟨z,hz,d,ht⟩ := (c.inverse Q).mp hq
  exact ⟨Q,hc,(c.inverse_codes hd Q).mpr ⟨z,hz,d,d.deep_iff.mpr (by
    rw [←hq.2.2,hc];omega),ht⟩⟩

end Cut

end Directions.Corona
