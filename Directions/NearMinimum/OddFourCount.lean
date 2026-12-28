module

public import Directions.NearMinimum.PaintParameters

/-!
# Number of affine classes at the odd boundary

For n = 5t and t odd at least three, take one sign per pair of
inverse noncentral pentagons. Normalization fixes the sign of the
first such pair. This leaves (t−3)/2 independent binary choices.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Pentagon

variable {n t : ℕ} {a g : ℂ}

namespace Pentagon

def family (n : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ f, Paint n f ∧ affineClass (shape n f) = C}

def parameters (t : ℕ) (a : ℂ) := ((upper t).erase a).powerset

def member (t : ℕ) (g : ℂ) (D : Finset ℂ) := affineClass (shape (5*t) (assign g D))

theorem member_inj (ho : Odd t) (ht : 1 < t) (hg : IsPrimitiveRoot g 5)
    (ha : a ∈ upper t) : Set.InjOn (member t g) ↑(parameters t a) := by
  intro D hD E hE he
  have hs := mem_powerset.mp hD
  have hr := mem_powerset.mp hE
  have hn : Odd (5*t) := Odd.mul (by decide) ho
  obtain ⟨hy,hy'⟩ := pre_mem ho ha
  have hu := fixed_rigid hn (dvd_mul_right ..) (by omega)
    (assign_paint hg ho D) (assign_paint hg ho E) (base_mem hg) hy hy'
    (assign_fixed hg ho ha hs) (assign_fixed hg ho ha hr) he
  ext x
  by_cases h : x ∈ upper t
  · obtain ⟨hx,hx'⟩ := pre_mem ho h
    have h' := hu (pre x) (foreign hx hx')
    rw [← not_iff_not,← assign_pre ho h g D,← assign_pre ho h g E,h']
  exact iff_of_false (fun hx => h (mem_erase.mp (hs hx)).2)
    (fun hx => h (mem_erase.mp (hr hx)).2)

theorem family_eq (ho : Odd t) (hg : IsPrimitiveRoot g 5) (ha : a ∈ upper t) :
    family (5*t) = member t g '' (↑(parameters t a) : Set (Finset ℂ)) := by
  ext C
  constructor
  · rintro ⟨f,hf,rfl⟩
    have hn : Odd (5*t) := Odd.mul (by decide) ho
    obtain ⟨hy,hy'⟩ := pre_mem ho ha
    obtain ⟨h,hh,hfix,he⟩ := hf.fixed hn (base_mem hg) hy hy'
    obtain ⟨D,hs,heq⟩ := parameterize ho hg hh hfix
    exact ⟨D,mem_powerset.mpr hs,by unfold member; rwa [← heq]⟩
  rintro ⟨D,_,rfl⟩
  exact ⟨_,assign_paint hg ho D,rfl⟩

/-- The counted family exists already for n = 15. -/
theorem count_family (ho : Odd t) (ht : 1 < t) :
    (family (5*t)).Finite ∧ (family (5*t)).ncard = 2^((t-3)/2) := by
  obtain ⟨a,ha⟩ := upper_exists ho ht
  have hg := isPrimitiveRoot_exp 5 (by decide)
  rw [family_eq ho hg ha]
  refine ⟨(finite_toSet _).image _,?_⟩
  rw [(Set.ncard_image_iff (finite_toSet _)).mpr (member_inj ho ht hg ha),
    Set.ncard_coe_finset,parameters,card_powerset,card_erase_of_mem ha]
  congr 1
  have := size_upper ho
  omega

end Pentagon

theorem odd_four_shapes (hn : 60000 ≤ n) (ho : Odd n) (hd : 5 ∣ n) :
    shapes n (2*n-4) = family n := by
  ext C
  constructor
  · rintro ⟨P,p,rfl,hg,hi,hm,rfl⟩
    obtain ⟨_,F,f,_,hf,hs⟩ := (odd_four_classification (p := p) hn ho).mp ⟨hg,hi,by omega⟩
    exact ⟨f,hf,by rw [← hs,affineClass_image]⟩
  rintro ⟨f,hf,rfl⟩
  obtain ⟨hg,hi,hm⟩ := hf.valid ho hd (by omega)
  exact ⟨_,0,shape_size ho f,hg,hi,hm,rfl⟩

theorem odd_four_empty (hn : 60000 ≤ n) (ho : Odd n) (hd : ¬ 5 ∣ n) :
    shapes n (2*n-4) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨P,p,rfl,hg,hi,hm,_⟩
  exact hd ((odd_four_classification (p := p) hn ho).mp ⟨hg,hi,by omega⟩).1

/-- Exact number, with finiteness included to disambiguate zero. -/
theorem odd_four_count (hn : 60000 ≤ n) (ho : Odd n) :
    (shapes n (2*n-4)).Finite ∧
      (shapes n (2*n-4)).ncard = if 5 ∣ n then 2^((n/5-3)/2) else 0 := by
  by_cases hd : 5 ∣ n
  · rw [ite_eq_left hd,odd_four_shapes hn ho hd]
    obtain ⟨t,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
    exact count_family (Nat.odd_mul.mp ho).2 (by omega)
  rw [ite_eq_right hd,odd_four_empty hn ho hd]
  simp

end Directions
