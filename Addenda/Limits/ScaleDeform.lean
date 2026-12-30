module

public import Addenda.Limits.ScaleLifts

/-!
# General position along the complement of a finite set of perturbations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

def shrink (n : ℕ) : ℂ := 1/(n:ℂ)

theorem shrink_limit : Tendsto shrink atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

theorem affine_ne (a : ℂ) (hb : b≠0) :
    ∀ᶠ n in atTop, (1-shrink n)*a + shrink n*b≠0 := by
  by_cases ha : a=0
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ha,mul_zero,zero_add]
    exact mul_ne_zero (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hn.ne')) hb
  have ht := (((tendsto_const_nhds (x:=(1:ℂ))).sub shrink_limit).mul_const a).add
      (shrink_limit.mul_const b)
  exact ht.eventually_ne (by simpa using ha)

theorem perturb_follows (x z : ι → ℂ) (a : ℂ) (S : Finset ι) :
    follows S (fun n => perturb x z a (shrink n)) (perturb x z a 0) atTop := by
  intro i _
  exact tendsto_const_nhds.add
    (((tendsto_const_nhds.sub shrink_limit).mul_const a).mul_const (z i))

theorem perturb_distinct (hx : x i≠x j) (z : ι → ℂ) (a : ℂ) :
    ∀ᶠ n in atTop, perturb x z a (shrink n) i ≠ perturb x z a (shrink n) j := by
  filter_upwards [affine_ne (perturb x z a 0 i-perturb x z a 0 j)
    (sub_ne_zero.mpr hx)] with n hn
  intro he
  apply hn
  unfold perturb at he ⊢
  linear_combination he

theorem stays_proper (hp : Proper S x y) (z : ι → ℂ) (a b : ℂ) :
    ∀ᶠ n in atTop, Proper S (perturb x z a (shrink n)) (perturb y z b (shrink n)) := by
  have h₁ : ∀ᶠ n in atTop, separate S (perturb x z a (shrink n)) (perturb y z b (shrink n)) := by
    unfold separate
    simp only [eventually_all_finset]
    intro i hi j hj
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ _ => hij
    by_cases hx : x i=x j
    · have hy : y i≠y j := fun he => hij (hp.sep i hi j hj hx he)
      filter_upwards [perturb_distinct hy z b] with _ he
      exact fun _ h => False.elim (he h)
    filter_upwards [perturb_distinct hx z a] with _ he
    exact fun h _ => False.elim (he h)
  have h₂ : ∀ᶠ n in atTop, general S (perturb x z a (shrink n)) (perturb y z b (shrink n)) := by
    unfold general
    simp only [eventually_all_finset]
    intro i hi j hj k hk
    by_cases ht : i≠j ∧ i≠k ∧ j≠k
    · have hg := hp.gen i hi j hj k hk ht.1 ht.2.1 ht.2.2
      filter_upwards [affine_ne (wedge (perturb x z a 0) (perturb y z b 0) i j k) hg]
        with n hn
      intro _ _ _
      rwa [perturb_wedge]
    exact Eventually.of_forall fun _ h₁ h₂ h₃ => False.elim (ht ⟨h₁,h₂,h₃⟩)
  exact (h₁.and h₂).mono fun _ h => ⟨h.1,h.2⟩

end Scale

end Directions
