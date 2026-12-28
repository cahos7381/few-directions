module

public import Directions.NearMinimum.RateRowsSkew

/-!
# Exactly two absent first directions from a fourfold class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

theorem single_ratio (f : FullShape X W V H) (hh : H.card=4) :
    ∃ u : ℂˣ, H \ V={u} := by
  have ht := card_sdiff_add_card_eq_card f.ratios
  rw [hh,f.count] at ht
  exact card_eq_one.mp (by omega)

theorem at_zero (o : Ringed X H) (f : FullShape X W V H) (hh : H.card=4)
    (h₀ : 1∈powerSet X H.card)
    (hu : ∀ a∈powerSet X H.card, ∀ b∈powerSet X H.card, a*b=1 → a=1 ∧ b=1) :
    (fiberAt W H.card 1).card=2 := by
  apply le_antisymm
  · obtain ⟨t,ht⟩ := single_ratio f hh
    apply square_bound_units _ (t*t)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨a,ha,x,hx,hn,rfl⟩ := (f.read _).mp hz
    rw [mul_pow] at he
    obtain ⟨h₁,h₂⟩ := hu _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hx) he
    have h₃ : x/a=t := mem_singleton.mp (ht ▸ mem_sdiff.mpr
      ⟨o.same_power.mp (h₂.trans h₁.symm),hn⟩)
    rw [div_eq_iff_eq_mul.mp h₃]
    rw [hh,show 4=2+2 by decide,pow_add,sq] at h₁
    calc
      _ = t*t*(a*a*(a*a)) := by ac_rfl
      _ = t*t := by rw [h₁,mul_one]
  apply two_lifts o square_bound_units f hh
  refine mem_sdiff.mpr ⟨by simpa using mul_mem_mul h₀ h₀,?_⟩
  intro hz
  obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp hz
  have := hu _ ha _ hb he
  exact hn (this.1.trans this.2.symm)

theorem four_cost (o : Ringed X H) (f : FullShape X W V H) (hh : H.card=4)
    (hp : 0<h) (hs : powerSet X H.card ⊆ cyc h)
    (h₀ : 1∈powerSet X H.card)
    (hu : ∀ a∈powerSet X H.card, ∀ b∈powerSet X H.card, a*b=1 → a=1 ∧ b=1)
    (hc : (cyc h).erase 1 ⊆ restricted (powerSet X H.card)) :
    W.card+2=4*h := by
  have ht : W.card=∑ t∈cyc h, (fiberAt W H.card t).card := by
    apply card_eq_sum_card_fiberwise (f:=(· ^ H.card))
    intro z hz
    have hm : z^H.card∈powerSet (X*X) H.card := mem_image_of_mem _ (subset_prod f hz)
    rw [Ringed.power_mul] at hm
    exact (cyc_group hp).mul_self.subset (mul_subset_mul hs hs hm)
  have hw := (cyc_group hp).one_mem
  rw [ht,←add_sum_erase _ _ hw,at_zero o f hh h₀ hu,
    sum_const_nat (m:=4) (fun t ht => (all_fiber o f (hc ht)).trans hh)]
  have he := card_erase_add_one hw
  rw [cyc_card hp] at he
  omega

end CompleteViews.Rates

end Directions
