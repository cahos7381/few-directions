module

public import Addenda.Limits.ScaleBound

/-!
# Scalar lifts that preserve the ratios of parallel edges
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

def obeys (x y z : ι → ℂ) :=
  ∀ i j k l, k≠l → ∀ t, ratio x y i j k l t → z i-z j = t*(z k-z l)

theorem coordinates_obey (x y : ι → ℂ) : obeys x y x ∧ obeys x y y :=
  ⟨fun _ _ _ _ _ _ h => h.1,fun _ _ _ _ _ _ h => h.2⟩

theorem obeys.linear (hu : obeys x y u) (hv : obeys x y v) (a b c : ℂ) :
    obeys x y (Scale.linear u v a b c) := by
  intro i j k l hn t ht
  exact linear_ratio (x:=u) (y:=v) ⟨hu i j k l hn t ht,hv i j k l hn t ht⟩ a b c

theorem obtain_ratio (he : bracket x y i j k l=0) (hne : x k≠x l ∨ y k≠y l) :
    ∃ t, ratio x y i j k l t := by
  unfold bracket at he
  rcases hne with hx|hy
  · have hn := sub_ne_zero.mpr hx
    refine ⟨(x i-x j)/(x k-x l),(div_mul_cancel₀ _ hn).symm,?_⟩
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hn).mpr
    linear_combination -he
  have hn := sub_ne_zero.mpr hy
  refine ⟨(y i-y j)/(y k-y l),?_,(div_mul_cancel₀ _ hn).symm⟩
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn).mpr
  linear_combination he

theorem ratio.bracket_zero (h : ratio x y i j k l t) : bracket x y i j k l=0 := by
  rw [bracket,h.1,h.2]
  ring

theorem obeys.preserves (hu : obeys x y u) (hv : obeys x y v) (hs : separate S x y) :
    preserves S x y u v := by
  intro i _ j _ k hk l hl _ hn he
  have hne : x k≠x l ∨ y k≠y l := by
    by_contra! h
    exact hn (hs k hk l hl h.1 h.2)
  obtain ⟨t,ht⟩ := obtain_ratio he hne
  exact ratio.bracket_zero (t:=t) ⟨hu i j k l hn t ht,hv i j k l hn t ht⟩

def perturb (x z : ι → ℂ) (a t : ℂ) (i : ι) := x i + (1-t)*a*z i

theorem obeys.perturb (hu : obeys x y u) (hz : obeys x y z) (a t : ℂ) :
    obeys x y (Scale.perturb u z a t) := by
  intro i j k l hn c ht
  unfold Scale.perturb
  linear_combination hu i j k l hn c ht + (1-t)*a*hz i j k l hn c ht

theorem perturb_wedge (x y z : ι → ℂ) (a b t : ℂ) (i j k : ι) :
    wedge (perturb x z a t) (perturb y z b t) i j k =
      (1-t)*wedge (perturb x z a 0) (perturb y z b 0) i j k + t*wedge x y i j k := by
  unfold wedge perturb
  ring

end Scale

end Directions
