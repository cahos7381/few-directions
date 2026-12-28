module

public import Directions.NearMinimum.RateRowsSquare

/-!
# Observations above an off-diagonal product of the quotient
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

def fiberAt (X : Finset G) (g : ℕ) (t : G) := X.filter (fun x => x^g=t)

theorem full_fiber (o : Ringed X H) (hz : z∈powerSet X H.card) :
    (fiberAt X H.card z).card=H.card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [fiberAt,o.fiber ha,card_translate]

theorem full_fiber_product (o : Ringed X H)
    (hz : z∈powerSet X H.card * powerSet X H.card) :
    (fiberAt (X*X) H.card z).card=H.card :=
  full_fiber o.prod_set (by rwa [Ringed.power_mul])

theorem subset_prod (f : FullShape X W V H) : W ⊆ X*X := by
  intro z hz
  obtain ⟨a,ha,x,hx,_,rfl⟩ := (f.read z).mp hz
  exact mul_mem_mul ha hx

theorem distinct_covered (o : Ringed X H) (f : FullShape X W V H)
    (hz : z^H.card∈restricted (powerSet X H.card)) : z∈W := by
  obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have h : (z/x)^H.card=y^H.card := by rw [div_pow,←he,mul_div_cancel_left]
  exact (f.read z).mpr ⟨x,hx,_,o.translates hy h,fun ht =>
    hn ((o.same_power.mpr (f.ratios ht)).symm.trans h),mul_div_cancel ..⟩

theorem all_fiber (o : Ringed X H) (f : FullShape X W V H)
    (hz : z∈restricted (powerSet X H.card)) :
    (fiberAt W H.card z).card=H.card := by
  have he : fiberAt W H.card z=fiberAt (X*X) H.card z := by
    apply Subset.antisymm (filter_subset_filter _ (subset_prod f))
    intro x hx
    have ht := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨distinct_covered o f (by rwa [ht]),ht⟩
  rw [he]
  exact full_fiber_product o (restricted_subset _ hz)

theorem missed_above (o : Ringed X H) (f : FullShape X W V H)
    (hx : z∈X*X) (hw : z∉W) : z^H.card∈Directions.missing (powerSet X H.card) := by
  refine mem_sdiff.mpr ⟨?_,fun h => hw (distinct_covered o f h)⟩
  rw [←Ringed.power_mul]
  exact mem_image_of_mem _ hx

theorem count_split (o : Ringed X H) (f : FullShape X W V H) :
    W.card=(restricted (powerSet X H.card)).card*H.card+
      ∑ t ∈ Directions.missing (powerSet X H.card), (fiberAt W H.card t).card := by
  have h : W.card=∑ t ∈ powerSet X H.card * powerSet X H.card, (fiberAt W H.card t).card := by
    rw [←Ringed.power_mul]
    exact card_eq_sum_card_fiberwise (f:=(· ^ H.card))
      (fun _ hx => mem_image_of_mem _ (subset_prod f hx))
  rw [h,←sum_sdiff (restricted_subset (powerSet X H.card)),add_comm]
  exact congrArg (· + _) (sum_const_nat (fun _ h => all_fiber o f h))

end CompleteViews.Rates

end Directions
