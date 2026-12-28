module

public import Directions.NearMinimum.RateRowsSpectrum

/-!
# Distinct end products of a short interval in an odd cyclic group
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

def Ends (Z : Finset ℂˣ) (a b : ℂˣ) :=
  a∈Z ∧ b∈Z ∧ a≠b ∧
  (∀ x∈Z, ∀ y∈Z, x*y=a*a → x=a ∧ y=a) ∧
  (∀ x∈Z, ∀ y∈Z, x*y=b*b → x=b ∧ y=b)

theorem short_ends (hs : 2≤s) (hh : h+1=2*s) :
    ∃ Z⊆cyc h, Z.card=s ∧ ∃ a b, Ends Z a b := by
  have hp : 0<h := by omega
  obtain ⟨z,hz⟩ := cyc_gen hp
  let Z := (range s).image (z ^ ·)
  have hv (i) (hi : i ∈ range s) : i<h := by rw [mem_range] at hi;omega
  refine ⟨Z,image_subset_iff.mpr (fun _ _ => cyc_index hp hz _),
    (card_image_of_injOn fun _ h _ h' => hz.pow_inj (hv _ h) (hv _ h')).trans (card_range s),
    z^0,z^(s-1),mem_image_of_mem _ (mem_range.mpr (by omega : 0<s)),
    mem_image_of_mem _ (mem_range.mpr (by omega : s-1<s)),?_,?_,?_⟩
  · intro he
    have := hz.pow_inj hp (by omega : s-1<h) he
    omega
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi hj
    rw [←pow_add,←pow_add] at he
    have := hz.pow_inj (by omega : i+j<h) (by omega : 0+0<h) he
    rw [show i=0 by omega,show j=0 by omega]
    exact ⟨rfl,rfl⟩
  intro x hx y hy he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hi hj
  rw [←pow_add,←pow_add] at he
  have := hz.pow_inj (by omega : i+j<h) (by omega : s-1+(s-1)<h) he
  rw [show i=s-1 by omega,show j=s-1 by omega]
  exact ⟨rfl,rfl⟩

theorem ends_missing (he : powerSet Y 2=Z) (ha : a∈Z)
    (ht : ∀ x∈Z, ∀ y∈Z, x*y=a*a → x=a ∧ y=a) : a∈Directions.missing Y := by
  have hm (x) (hx : x∈Y) : x^2∈Z := he ▸ mem_image_of_mem _ hx
  rw [←he] at ha
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
  apply mem_sdiff.mpr
  refine ⟨by rw [sq];exact mul_mem_mul hc hc,?_⟩
  intro hr
  obtain ⟨x,hx,y,hy,hn,he'⟩ := mem_restricted.mp hr
  have hh := (ht _ (hm x hx) _ (hm y hy) (by rw [←mul_pow,he',sq (c^2)])).1
  rw [sq x,←he'] at hh
  exact hn (mul_left_cancel hh)

end CompleteViews.Rates

end Directions
