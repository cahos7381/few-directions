module

public import Addenda.Limits.ParcelWitness

/-!
# Distinct limiting slopes separate the actual cross-direction bundles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}
open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

def bundle (S : Finset ι) (x y u v : ι → ℂ) (d : ℂ) :=
  (((S ×ˢ S).filter fun p => x p.1 ≠ x p.2 ∧ Gauge.slope x y p.1 p.2 = d).image
    (fun p => Gauge.slope u v p.1 p.2))

theorem bundle_mem : a∈bundle S x y u v d ↔
    ∃ i∈S, ∃ j∈S, x i≠x j ∧ Gauge.slope x y i j=d ∧ Gauge.slope u v i j=a := by
  simp only [bundle,mem_image,Prod.exists,mem_filter,mem_product]
  grind

theorem bundle_sub (hs : Set.InjOn u ↑S) (x y v : ι → ℂ) (d : ℂ) :
    bundle S x y u v d ⊆ dirs S u v := by
  intro a ha
  obtain ⟨i,hi,j,hj,hn,_,rfl⟩ := bundle_mem.mp ha
  exact here hi hj fun he => hn (congrArg x (hs hi hj he))

theorem bundle_covers (S : Finset ι) (x y u v : ι → ℂ) (d t : ℂ) :
    covers (row S x y d t) u v x (bundle S x y u v d) := by
  intro i hi j hj hn
  exact bundle_mem.mpr ⟨i,(row_mem.mp hi).1,j,(row_mem.mp hj).1,hn,
    (Gauge.slope_eq hn).mpr (row_along hi hj),rfl⟩

def respects (S : Finset ι) (x y u v : ι → ℂ) :=
  ∀ i∈S, ∀ j∈S, ∀ k∈S, ∀ l∈S,
    x i≠x j → x k≠x l → Gauge.slope u v i j=Gauge.slope u v k l →
    Gauge.slope x y i j=Gauge.slope x y k l

theorem respects.disjoint (hr : respects S x y u v) :
    (↑(dirs S x y) : Set ℂ).PairwiseDisjoint (bundle S x y u v) := by
  intro a _ b _ hn
  apply Finset.disjoint_left.mpr
  intro d h₁ h₂
  obtain ⟨i,hi,j,hj,hij,rfl,he⟩ := bundle_mem.mp h₁
  obtain ⟨k,hk,l,hl,hkl,rfl,he'⟩ := bundle_mem.mp h₂
  exact hn (hr i hi j hj k hk l hl hij hkl (he.trans he'.symm))

def follows (S : Finset ι) (w : α → ι → ℂ) (x : ι → ℂ) (F : Filter α) :=
  ∀ i∈S, Tendsto (fun a => w a i) F (𝓝 (x i))

theorem follows.slope (hx : follows S w x F) (hy : follows S g y F)
    (hi : i∈S) (hj : j∈S) (hn : x i≠x j) :
    Tendsto (fun u => Gauge.slope (w u) (g u) i j) F (𝓝 (Gauge.slope x y i j)) :=
  ((hy i hi).sub (hy j hj)).div ((hx i hi).sub (hx j hj)) (sub_ne_zero.mpr hn)

theorem follows.respects (hx : follows S w x F) (hy : follows S g y F) :
    ∀ᶠ a in F, respects S x y (w a) (g a) := by
  unfold Parcel.respects
  simp only [eventually_all_finset]
  intro i hi j hj k hk l hl
  by_cases he : x i≠x j ∧ x k≠x l ∧ Gauge.slope x y i j≠Gauge.slope x y k l
  · obtain ⟨h₁,h₂,h₃⟩ := he
    have ht := (hx.slope hy hi hj h₁).sub (hx.slope hy hk hl h₂)
    filter_upwards [ht.eventually_ne (sub_ne_zero.mpr h₃)] with a ha
    exact fun _ _ he => False.elim (ha (sub_eq_zero.mpr he))
  exact Eventually.of_forall (fun _ h₁ h₂ _ => by_contra fun h₃ => he ⟨h₁,h₂,h₃⟩)

end Parcel

end Directions
