/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffLevels
public import Profile31.Upper.CGTwoWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A common monomial changes the shifts into words indexed by one enlarged simplex. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Algebraic

variable {d r m n : ℕ} {q : Fin d → ℂˣ} {v : Fin r → ℂ} {u x : ℂ}
    {S : Finset Chart} {P : Finset ℂ}

def letters (q : Fin d → ℂˣ) (v : Fin r → ℂ) : Set ℂ :=
  {x | ∃ j : Fin r,∃ a : Fin d → ℕ,x=power q a*v j}

def directions (q : Fin d → ℂˣ) (v : Fin r → ℂ) (n : ℕ) : Finset ℂ :=
  (univ ×ˢ levels q n).image fun p => v p.1/p.2

theorem card_directions (q : Fin d → ℂˣ) (v : Fin r → ℂ) (n : ℕ) :
    (directions q v n).card ≤ r*(n+d).choose d := by
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (count q n)

theorem divide (hu : u∈levels q n) (hx : x∈directions q v m) :
    x/u∈directions q v (m+n) := by
  obtain ⟨⟨i,t⟩,ht,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨(i,t*u),mem_product.mpr ⟨mem_univ _,multiply (mem_product.mp ht).2 hu⟩,
    (div_div ..).symm⟩

theorem bound (hp : (↑P : Set ℂ) ⊆ letters q v) :
    ∃ C : ℕ, ∀ p∈P,∃ j : Fin r,∃ a : Fin d → ℕ,
      (∀ i,a i≤C) ∧ p=power q a*v j := by
  have h : ∀ p : P, ∃ j : Fin r, ∃ a : Fin d → ℕ, p.val=power q a*v j :=
    fun p => hp p.property
  choose j a he using h
  let C := P.attach.sup fun p => univ.sup (a p)
  refine ⟨C,?_⟩
  intro p hp
  let t : P := ⟨p,hp⟩
  exact ⟨j t,a t,fun i => (le_sup (f:=a t) (mem_univ i)).trans
    (le_sup (f:=fun w => univ.sup (a w)) (mem_attach _ t)),he t⟩

theorem translate (hp : (↑P : Set ℂ) ⊆ letters q v) :
    ∃ w : Fin r → ℂ,∃ m : ℕ,P ⊆ directions q w m := by
  obtain ⟨C,hC⟩ := bound hp
  let D := power q (fun _ => C)
  refine ⟨fun i => D*v i,d*C,?_⟩
  intro p hp
  obtain ⟨j,a,ha,rfl⟩ := hC p hp
  let b := fun i => C-a i
  have hs : ∑ i,b i ≤ d*C := by
    apply (sum_le_card_nsmul univ b C (fun i _ => Nat.sub_le _ _)).trans
    simp
  have hb := power_mem q hs
  have he : D = power q a * power q b := by
    unfold D power
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [←pow_add,Nat.add_sub_of_le (ha i)]
  refine mem_image.mpr ⟨(j,power q b),mem_product.mpr ⟨mem_univ _,hb⟩,?_⟩
  change D*v j/power q b=power q a*v j
  rw [he,div_eq_iff (nonzero hb),mul_right_comm]

structure Data (S : Finset Chart) (q : Fin d → ℂˣ) (r : ℕ) where
  w : Fin r → ℂ
  m : ℕ
  c : ℕ
  pos : 0<c
  words : ∀ g∈S, Word (directions q w m) g.2 c

theorem data (v : Fin r → ℂ) (ht : ∀ z∈S,z.2∈Submodule.span ℤ (letters q v)) :
    Nonempty (Data S q r) := by
  have hs : ∀ z : S, ∃ P : Finset ℂ, (↑P : Set ℂ) ⊆ letters q v ∧
      z.val.2∈Submodule.span ℤ (↑P : Set ℂ) :=
    fun z => Submodule.mem_span_finite_of_mem_span (ht _ z.property)
  choose B hB hm using hs
  let P := S.attach.biUnion B
  have hp : (↑P : Set ℂ) ⊆ letters q v := by
    intro y hy
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp (show y∈P from hy)
    exact hB z hz
  obtain ⟨w,m,h⟩ := translate hp
  have hw : ∀ y∈S.image Prod.snd, ∃ c, Word (directions q w m) y c := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    let u : S := ⟨z,hz⟩
    have hu : ∀ p∈B u, p*1∈directions q w m := by
      intro p h
      rw [mul_one]
      exact ‹P ⊆ directions q w m› (mem_biUnion.mpr ⟨u,mem_attach _ _,h⟩)
    simpa only [mul_one] using Word.of_span_mul (hm u) hu
  obtain ⟨c,hc,hW⟩ := Word.uniform hw
  exact ⟨⟨w,m,c,hc,fun _ hz => hW _ (mem_image_of_mem _ hz)⟩⟩

end Wulff

end ComplexGap

end Directions.Critical
