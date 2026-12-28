module

public import Directions.NearMinimum.RateRowsThird

/-!
# A missed lift over a square in a fourfold quotient has a unique preimage pair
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

theorem few_reps (hsq : SquareBound G) (f : FullShape X W V H) (hw : z∉W) :
    (X.filter fun a => z/a∈X).card≤6 := by
  let C (u : G) := X.filter (fun a => a*a=z/u)
  have ht : (X.filter fun a => z/a∈X) ⊆ V.biUnion C := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    have hv : z/a/a∈V := by
      by_contra hn
      exact hw ((f.read z).mpr ⟨a,ha,_,hx,hn,mul_div_cancel ..⟩)
    refine mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨ha,?_⟩⟩
    rw [div_div,div_div_cancel]
  have ht' := card_biUnion_le_card_mul V C 2 (fun _ _ =>
    hsq _ _ (fun _ h => (mem_filter.mp h).2))
  exact (card_le_card ht).trans (by rw [f.count] at ht';exact ht')

theorem two_orbits (o : Ringed X H) (hsq : SquareBound G) (f : FullShape X W V H)
    (hh : H.card=4) (hw : z∉W)
    (hx : x∈powerSet X H.card) (hy : y∈powerSet X H.card)
    (he : x*x=z^H.card) (he' : y*y=z^H.card) : x=y := by
  by_contra hn
  have ht {b} (hb : b∈powerSet X H.card) (h : b*b=z^H.card) :
      fiberAt X H.card b ⊆ (X.filter fun a => z/a∈X) := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,o.translates hw ?_⟩
    rw [div_pow,he,←h,mul_div_cancel_right]
  have hd : Disjoint (fiberAt X H.card x) (fiberAt X H.card y) :=
    disjoint_left.mpr (fun _ h h' => hn ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2))
  have hu := (card_le_card (union_subset (ht hx he) (ht hy he'))).trans (few_reps hsq f hw)
  rw [card_union_of_disjoint hd,full_fiber o hx,full_fiber o hy,hh] at hu
  omega

theorem unique_missing (o : Ringed X H) (hsq : SquareBound G) (f : FullShape X W V H)
    (hh : H.card=4) (hz : z∈X*X) (hw : z∉W) :
    ∃ c∈powerSet X H.card, ∀ a∈powerSet X H.card, ∀ b∈powerSet X H.card,
      a*b=c*c → a=c ∧ b=c := by
  have hm := missed_above o f hz hw
  obtain ⟨c,hc,he⟩ := exists_square_of_missing hm
  refine ⟨c,hc,?_⟩
  intro a ha b hb h
  have ht : a*b=z^H.card := h.trans he
  have hu := eq_of_missing ha hb (show a*b∈Directions.missing (powerSet X H.card) by rwa [ht])
  subst b
  exact ⟨two_orbits o hsq f hh hw ha hc ht he,two_orbits o hsq f hh hw ha hc ht he⟩

end CompleteViews.Rates

end Directions
