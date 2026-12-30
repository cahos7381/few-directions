/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichOverlap

/-!
# Fixed products of popular reverse quotients have linear growth
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {N K L M C B n r t s : ℕ}

open Dilations

namespace Quotients

variable {G : Type*} [Group G] {X Y D S U A F H : Finset G} {x y z u v : G} {i : G × G}

def join (i : G × G) := i.1*i.2

theorem absorb (A X : Finset G) (C : ℕ) :
    (X * popular A C / A).card*A.card ≤ C*((X/A).card*(A/A).card) := by
  rw [←card_product (X/A) (A/A)]
  apply count (f:=join)
  intro g hg
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_div.mp hg
  obtain ⟨x,hx,h,hh,rfl⟩ := mem_mul.mp hv
  refine (mem_filter.mp hh).2.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun e : G × G => (x/e.1,e.2/w))
  · rintro ⟨u,v⟩ he
    obtain ⟨he,hh'⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨div_mem_div hx hu,div_mem_div hv hw⟩,?_⟩
    change x/u*(v/w) = x*h/w
    change u⁻¹*v = h at hh'
    simp only [←hh',div_eq_mul_inv,mul_assoc]
  exact fun _ _ _ _ he => Prod.ext (div_right_inj.mp (Prod.mk.inj he).1)
    (div_left_inj.mp (Prod.mk.inj he).2)

theorem growth (hn : 0 < A.card) (hk : (A/A).card ≤ K*A.card) (r C : ℕ) :
    ((popular A C)^r/A).card ≤ (C*K)^r*A.card := by
  induction r with
  | zero =>
    have hh : (1:Finset G)/A = A⁻¹ := by rw [div_eq_mul_inv,one_mul]
    rw [pow_zero,pow_zero,one_mul,hh,card_inv]
  | succ r ih =>
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_right _ hn
    apply (absorb ..).trans
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih hk)).trans_eq (by ring)

theorem powers (hn : 0 < A.card) (hk : (A/A).card ≤ K*A.card) (r C : ℕ) :
    ((popular A C)^r).card ≤ (C*K)^r*A.card :=
  (card_le_card_div_right (card_pos.mp hn)).trans (growth hn hk r C)

theorem slice_card (A H : Finset G) (a : G) :
    (slice A H a).card ≤ H.card := by
  apply card_le_card_of_injOn (fun b => a⁻¹*b)
  · exact fun _ hb => (mem_filter.mp hb).2
  exact fun _ _ _ _ he => mul_left_cancel he

theorem control (hn : 0 < A.card) (hk : (A/A).card ≤ K*A.card) :
    ∃ H, (∀ h ∈ H, h⁻¹ ∈ H) ∧
      (∀ r : ℕ, (H^r).card ≤ (2*K*K)^r*A.card) ∧
      ∃ a ∈ A, A.card ≤ 2*K*(slice A H a).card := by
  exact ⟨popular A (2*K),fun _ => popular_inverse,fun r => powers hn hk r _,many_slice hn hk⟩

end Quotients

end Directions.BandGap.Lift.Rich
