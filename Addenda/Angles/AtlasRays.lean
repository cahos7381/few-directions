module

public import Addenda.Results.JamisonParcel

/-!
# The projective complex direction, including vertical edges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Atlas

open scoped Classical
open Gauge Parcel
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

def separate (S : Finset ι) (x y : ι → ℂ) :=
  ∀ i∈S, ∀ j∈S, x i=x j → y i=y j → i=j

structure Proper (S : Finset ι) (x y : ι → ℂ) : Prop where
  sep : separate S x y
  gen : general S x y

def bracket (x y : ι → ℂ) (i j k l : ι) :=
  (x i-x j)*(y k-y l)-(x k-x l)*(y i-y j)

def angle (x y : ι → ℂ) (i j : ι) : Option ℂ :=
  if x i=x j then none else some (Gauge.slope x y i j)

def edges (S : Finset ι) := (S ×ˢ S).filter fun p => p.1 ≠ p.2

theorem edges_mem {p : ι × ι} :
    p∈edges S ↔ p.1∈S ∧ p.2∈S ∧ p.1≠p.2 := by
  simp [edges,and_assoc]

def rays (S : Finset ι) (x y : ι → ℂ) := (edges S).image fun ij => angle x y ij.1 ij.2

theorem angle_sound (he : angle x y i j=angle x y k l) :
    bracket x y i j k l=0 := by
  by_cases h₁ : x i=x j <;> by_cases h₂ : x k=x l
  · simp [bracket,h₁,h₂]
  · simp [angle,h₁,h₂] at he
  · simp [angle,h₁,h₂] at he
  simp only [angle,h₁,h₂,ite_false,Option.some.injEq,Gauge.slope] at he
  have hh := (div_eq_div_iff (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)).mp he
  unfold bracket
  linear_combination -hh

theorem separate.complete (hs : separate S x y)
    (hi : i∈S) (hj : j∈S) (hk : k∈S) (hl : l∈S)
    (hn : i≠j) (hn' : k≠l) (he : bracket x y i j k l=0) :
    angle x y i j=angle x y k l := by
  unfold bracket at he
  by_cases h₁ : x i=x j
  · have hy : y i≠y j := fun h => hn (hs i hi j hj h₁ h)
    have h₂ : x k=x l := by
      rw [h₁,sub_self,zero_mul,zero_sub,neg_eq_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hy))
    simp only [angle,h₁,h₂,ite_true]
  have h₂ : x k≠x l := by
    intro hh
    have hy : y k≠y l := fun h => hn' (hs k hk l hl hh h)
    rw [hh,sub_self,zero_mul,sub_zero] at he
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr hy) he
  simp only [angle,h₁,h₂,ite_false,Option.some.injEq,Gauge.slope]
  apply (div_eq_div_iff (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)).mpr
  linear_combination -he

theorem finite_chart (hs : Set.InjOn x ↑S) (y : ι → ℂ) :
    (rays S x y).card = (dirs S x y).card := by
  have he : rays S x y=(dirs S x y).image some := by
    ext d
    constructor
    · intro hd
      obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp hd
      obtain ⟨hi,hj,hn⟩ := edges_mem.mp hh
      have hn' : x i≠x j := fun h => hn (hs hi hj h)
      exact mem_image.mpr ⟨_,here hi hj hn',by simp [angle,hn']⟩
    intro hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    obtain ⟨i,hi,j,hj,hn,rfl⟩ := mem_dirs.mp he
    exact mem_image.mpr ⟨(i,j),edges_mem.mpr ⟨hi,hj,ne_of_apply_ne x hn⟩,
      by simp [angle,hn]⟩
  rw [he,card_image_of_injective _ (show Function.Injective (@Option.some ℂ) from fun _ _ he => Option.some.inj he)]

end Atlas

end Directions
