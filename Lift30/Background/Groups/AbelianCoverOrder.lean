module

public import Lift30.Background.Groups.AbelianCoverFrobenius

/-!
# Controlling the order and squaring in a finite subgroup
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
omit [DecidableEq G] in
theorem subgroup_card (h : IsFiniteSubgroup H) : Nat.card h.subgroup=H.card := by
  change Nat.card (↑H:Set G)=H.card
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]

omit [DecidableEq G] in
theorem subgroup_inj (h : IsFiniteSubgroup H) (hl : Nat.Coprime l H.card) :
    Set.InjOn (fun x : G => x^l) (↑H) := by
  intro x hx y hy he
  change x^l=y^l at he
  have hv : orderOf (x/y)∣l := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [div_pow,he,div_self'])
  have ht : x/y∈h.subgroup := h.div_mem hx hy
  have hw := orderOf_dvd_natCard (⟨x/y,ht⟩ : h.subgroup)
  rw [subgroup_card,Subgroup.orderOf_mk] at hw
  have hh := Nat.dvd_gcd hv hw
  rw [hl.gcd_eq_one,Nat.dvd_one] at hh
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hh)

omit [DecidableEq G] in
theorem fifth_order (h : IsFiniteSubgroup H) (he : ∀ x∈H, x^5=1) :
    ∃ e : ℕ, H.card=5^e := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : Finite h.subgroup := by
    change Finite (↑H:Set G)
    exact H.finite_toSet.to_subtype
  have hg : IsPGroup 5 h.subgroup := by
    intro x
    refine ⟨1,?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow,pow_one]
    exact he x.val x.property
  rw [←subgroup_card h]
  exact IsPGroup.iff_card.mp hg

theorem abelian_inj (h : IsFiniteSubgroup (restricted A))
    (he : (restricted A).card=2*k^2+2*k+1) : SqInj A ∧ CubeInj A := by
  have ht := size23 k
  rw [←he] at ht
  refine ⟨?_,subgroup_inj h (Nat.prime_three.coprime_iff_not_dvd.mpr ht.2)⟩
  unfold SqInj
  simpa only [sq] using subgroup_inj h (Nat.coprime_two_left.mpr ht.1)

end Pressure.Cover

end Directions
