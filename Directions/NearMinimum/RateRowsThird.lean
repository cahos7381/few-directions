module

public import Directions.NearMinimum.RateRowsRead

/-!
# Equilateral rows give exactly three copies of a restricted product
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

theorem three_cost (o : Ringed X V) (f : FullShape X W V V) :
    W.card=(restricted (powerSet X V.card)).card * 3 := by
  have he : ∀ z ∈ W, z^V.card∈restricted (powerSet X V.card) := by
    intro z hz
    obtain ⟨a,ha,x,hx,hn,rfl⟩ := (f.read z).mp hz
    rw [mul_pow]
    exact mul_mem_restricted (mem_image_of_mem _ ha) (mem_image_of_mem _ hx)
      (fun h => hn (o.same_power.mp h.symm))
  have ht : W.card=∑ t ∈ restricted (powerSet X V.card), (fiberAt W V.card t).card :=
    card_eq_sum_card_fiberwise (f:=(· ^ V.card)) he
  exact ht.trans (sum_const_nat fun _ h => (all_fiber o f h).trans f.count)

theorem third_rate {X W V : Finset ℂˣ} (hu : ∀ u∈coords X, ‖u‖=1)
    (f : FullShape X W V V) (hm : W ≠ X*X) :
    2*X.card≤W.card+12 ∧ 3∣W.card ∧ 3∣X.card := by
  have o : Ringed X V := ⟨f.group,f.action,roots_group f.group⟩
  obtain ⟨z,hz,hw⟩ := not_subset.mp (show ¬X*X⊆W from
    fun h => hm (Subset.antisymm (subset_prod f) h))
  have h₁ := (circle_missing (power_units hu V.card) ⟨_,missed_above o f hz hw⟩).1
  have h₂ := o.cardinal
  have h₃ := three_cost o f
  rw [f.count] at h₁ h₂ h₃
  omega

theorem unique_lower (hz : z∈X)
    (hu : ∀ a∈X, ∀ b∈X, a*b=z*z → a=z ∧ b=z) :
    2*X.card≤(X*X).card+1 := by
  have ht : 1∈translate z⁻¹ X := mem_translate_iff.mpr ⟨_,hz,inv_mul_cancel _⟩
  have he : Energy.UniqueOne (translate z⁻¹ X) (translate z⁻¹ X) := by
    refine ⟨ht,ht,?_⟩
    intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hb
    rw [mul_mul_mul_comm,←mul_inv_rev] at h
    rw [(hu _ hx _ hy (inv_mul_eq_one.mp h).symm).1,inv_mul_cancel]
  have h := Energy.scherk he
  rw [card_translate,←translate_mul,mul_comm X,←translate_mul,card_translate,card_translate] at h
  rwa [two_mul]

end CompleteViews.Rates

end Directions
