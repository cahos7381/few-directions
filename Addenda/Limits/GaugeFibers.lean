module

public import Addenda.Limits.GaugeOrtho

/-!
# Decomposition of the pair energy into parallel lines
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Gauge

open scoped Classical
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

def height (x y : ι → ℂ) (d : ℂ) (i : ι) := y i - d*x i

def row (S : Finset ι) (x y : ι → ℂ) (d t : ℂ) :=
  S.filter (fun i => height x y d i = t)

theorem height_eq : height x y d i = height x y d j ↔ along x y d i j := by
  unfold height along
  constructor <;> intro h <;> linear_combination h

theorem row_mem : i∈row S x y d t ↔ i∈S ∧ height x y d i=t := mem_filter

theorem row_sub (S : Finset ι) (x y : ι → ℂ) (d t : ℂ) : row S x y d t ⊆ S :=
  filter_subset ..

theorem row_along (hi : i∈row S x y d t) (hj : j∈row S x y d t) : along x y d i j :=
  height_eq.mp ((row_mem.mp hi).2.trans (row_mem.mp hj).2.symm)

def slope (x y : ι → ℂ) (i j : ι) := (y i-y j)/(x i-x j)

theorem slope_eq (h : x i ≠ x j) :
    slope x y i j=d ↔ along x y d i j :=
  div_eq_iff (sub_ne_zero.mpr h)

theorem along_slope (h : x i ≠ x j) : along x y (slope x y i j) i j :=
  (slope_eq h).mp rfl

def present (S : Finset ι) (x y : ι → ℂ) (d : ℂ) : Prop :=
  ∃ i∈S, ∃ j∈S, x i ≠ x j ∧ slope x y i j = d

def dirs (S : Finset ι) (x y : ι → ℂ) :=
  (((S ×ˢ S).filter fun p => x p.1 ≠ x p.2).image (fun p => slope x y p.1 p.2))

theorem mem_dirs : d ∈ dirs S x y ↔ present S x y d := by
  simp only [dirs,mem_image,Prod.exists,mem_filter,mem_product,present]
  grind

theorem here (hi : i∈S) (hj : j∈S) (hne : x i ≠ x j) :
    slope x y i j ∈ dirs S x y :=
  mem_dirs.mpr ⟨i,hi,j,hj,hne,rfl⟩

def bill (S : Finset ι) (u v : ι → ℂ) :=
  ∑ i∈S, ∑ j∈S, lengthSq u v i j

theorem bill_nonneg (S : Finset ι) (u v : ι → ℂ) : 0 ≤ bill S u v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem row_sum (S : Finset ι) (x y : ι → ℂ) (d : ℂ) (g : ι → ℝ) :
    ∑ t∈S.image (height x y d), ∑ i∈row S x y d t, g i = ∑ i∈S, g i :=
  sum_fiberwise_of_maps_to (g:=height x y d) (fun _ hi => mem_image_of_mem _ hi) g

theorem along_sum (S : Finset ι) (x y u v : ι → ℂ) (d : ℂ) :
    ∑ t∈S.image (height x y d), bill (row S x y d t) u v =
      ∑ i∈S, ∑ j∈S, if along x y d i j then lengthSq u v i j else 0 := by
  rw [← row_sum S x y d (fun i => ∑ j∈S, if along x y d i j then lengthSq u v i j else 0)]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  congr 1
  ext j
  rw [row_mem,mem_filter,← height_eq,(row_mem.mp hi).2,eq_comm (a:=t)]

theorem split_energy (hc : Chart S x y)
    (h : ∀ i j, x i=x j → y i=y j → u i=u j ∧ v i=v j) :
    ∑ d∈dirs S x y, ∑ t∈S.image (height x y d), bill (row S x y d t) u v = bill S u v := by
  simp_rw [along_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases he : x i = x j
  · obtain ⟨hu,hv⟩ := h i j he (hc.sep i hi j hj he)
    simp [lengthSq,hu,hv]
  simp_rw [← slope_eq he]
  simp [Finset.sum_ite_eq,here hi hj he]

end Gauge

end Directions
