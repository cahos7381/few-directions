module

public import Addenda.Angles.Grid28DoubleCount
public import Addenda.Counting.Corona28OppositeCount

/-!
# A closed formula for the circular part of the extremal fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

theorem parts (k : ℕ) (d : ℂ) (h n : ℕ) :
    circular (hole k d) h n=children (parents k d true) h n ∪ children (parents k d false) h n := by
  ext Z
  simp only [circular,samples,mem_image,mem_biUnion,children,sampleClasses,parents,mem_union,
    mem_filter,iff_true, Bool.false_eq_true,iff_false]
  constructor
  · rintro ⟨P,⟨X,hx,hp⟩,rfl⟩
    by_cases hf : AntipodeFree X
    · exact Or.inl ⟨X,⟨hx,hf⟩,P,hp,rfl⟩
    exact Or.inr ⟨X,⟨hx,hf⟩,P,hp,rfl⟩
  rintro (⟨X,⟨hx,-⟩,P,hp,rfl⟩|⟨X,⟨hx,-⟩,P,hp,rfl⟩) <;>
    exact ⟨P,⟨X,hx,hp⟩,rfl⟩

theorem distinct_parts (hk : 0<k) (hd : d^k= -1) (hh : 0<h) (hn : 5≤n)
    (hl : 5≤k*h) (hw : (2*k-1)*h<2*n) :
    Disjoint (children (parents k d true) h n) (children (parents k d false) h n) := by
  apply disjoint_left.mpr
  intro Z hz hz'
  obtain ⟨X,hx,h₁⟩ := mem_biUnion.mp hz
  obtain ⟨Y,hy,h₂⟩ := mem_biUnion.mp hz'
  obtain ⟨s,hr,hf⟩ := (is_parent hk hd).mp hx
  obtain ⟨t,hr',hg⟩ := (is_parent hk hd).mp hy
  have hu := ((solution_hole hk hd).mpr ⟨s,hr⟩).unit
  have hv := ((solution_hole hk hd).mpr ⟨t,hr'⟩).unit
  have he := overlap hu hv hh hn (by rwa [s.size]) (by rwa [s.size]) (by rwa [t.size]) h₁ h₂
  have hm := (mates_iff hk hd hh hl (mem_filter.mp hx).1).mpr ⟨(mem_filter.mp hy).1,he⟩
  exact Bool.false_ne_true (hg.mp ((types s t hm).mpr (hf.mpr rfl)))

theorem parents_true (hk : 0<k) (hd : d^k= -1) :
    (parents k d true).card=oppositeCount k := by
  rw [opposite_eq hk hd,parents,oppositeFree]
  simp

theorem parents_false (hk : 0<k) (hd : d^k= -1) :
    (parents k d false).card=Critical.primitiveCount k-oppositeCount k := by
  rw [←parents_true hk hd,Critical.primitive_eq hk,←decoded_count hk hd]
  have he : (parents k d true).card+(parents k d false).card=(catalogue (hole k d)).card := by
    simp only [parents,iff_true,Bool.false_eq_true,iff_false]
    exact card_filter_add_card_filter_not _
  omega

def axisCount (k h n : ℕ) := oppositeCount k * longCount k h n / 2

def circleCount (k h n : ℕ) :=
  axisCount k h n + (Critical.primitiveCount k-oppositeCount k)*turns (k*h) h n/4

theorem axis_size (hk : 0<k) (hd : d^k= -1) (hh : 5≤h) (hn : 5≤n)
    (hl : 5≤k*h) (hw : (2*k-1)*h<2*n) :
    (children (parents k d true) h n).card=axisCount k h n := by
  have he := family_count hk hd hh hn hl hw true
  rw [parents_true hk hd,ite_eq_left rfl,ite_eq_left rfl] at he
  rw [axisCount,←he,Nat.mul_div_cancel _ (by decide)]

theorem circle_size (hk : 0<k) (hd : d^k= -1) (hh : 5≤h) (hn : 5≤n)
    (hl : 5≤k*h) (hw : (2*k-1)*h<2*n) :
    (circular (hole k d) h n).card=circleCount k h n := by
  have he := family_count hk hd hh hn hl hw false
  rw [parents_false hk hd,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true] at he
  rw [parts,card_union_of_disjoint (distinct_parts hk hd (by omega) hn hl hw),
    axis_size hk hd hh hn hl hw,circleCount,←he,Nat.mul_div_cancel _ (by decide)]

end LatticeGrid

end Bands
end Directions
