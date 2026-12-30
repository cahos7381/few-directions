module

public import Lift30.Background.Groups.SpanSite

/-!
# Cover the lower half once and reuse one summand in the upper half
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

theorem front_half (ha : EndBlock A a d) (hb : Mixed A B d e)
    (hz : d+e+2≤z) (hl : z<2*d+l*(d+e+1)) (hs : 1≤s) (hu : s≤z) :
    ∃ i∈A, ∃ j∈joined A B d e z l, i≠j ∧ j<z ∧ i+j=s := by
  have := ha.width
  have := ha.lower
  by_cases hx : s<2*d
  · have ht : s∈sums A := by rw [ha.cover,mem_Icc];omega
    obtain ⟨i,hi,j,hj,hne,he⟩ := mem_sums.mp ht
    have := mem_range.mp (ha.bound hj)
    exact ⟨i,hi,j,front hj,hne,by omega,he⟩
  obtain ⟨k,hk,h₁,h₂,h₃,h₄⟩ := site_near (by omega) hz hl (by omega : 2*d≤s) hu
  obtain ⟨i,hi,j,hj,he⟩ := hb.cover (s-site d e z k) (by omega)
  have := mem_range.mp (ha.bound hi)
  have := mem_range.mp (hb.bound hj)
  exact ⟨i,hi,_,amid hk (place_mem hj _),by omega,by omega,by omega⟩

theorem join_cover (ha : EndBlock A a d) (hb : Mixed A B d e)
    (hz : d+e+2≤z) (hl : z<2*d+l*(d+e+1)) :
    sums (joined A B d e z l)=Icc 1 (2*(z+d)-1) := by
  have := ha.width
  have := ha.lower
  apply Subset.antisymm
  · have h := sums_mono (joined_bound (l:=l) ha hb hz)
    rwa [interval (by omega : 2≤z+d+1),show 2*(z+d+1)-3=2*(z+d)-1 by omega] at h
  intro s hs
  rw [mem_Icc] at hs
  by_cases h : s≤z
  · obtain ⟨i,hi,j,hj,hne,-,he⟩ := front_half ha hb hz hl hs.1 h
    exact mem_sums.mpr ⟨_,front hi,_,hj,hne,he⟩
  by_cases h' : s≤2*z
  · obtain ⟨i,hi,j,hj,-,hj',he⟩ := front_half ha hb hz hl (s:=s-z) (by omega) (by omega)
    exact mem_sums.mpr ⟨_,back (place_mem hi z),_,hj,by omega,by omega⟩
  have ht : s-2*z∈sums A := by rw [ha.cover,mem_Icc];omega
  obtain ⟨i,hi,j,hj,hne,he⟩ := mem_sums.mp ht
  exact mem_sums.mpr ⟨_,back (place_mem hi z),_,back (place_mem hj z),by omega,by omega⟩

theorem combine (ha : EndBlock A a d) (hb : Mixed A B d e)
    (hz : d+e+2≤z) (hl : z<2*d+l*(d+e+1)) :
    EndBlock (joined A B d e z l) a (z+d) :=
  ⟨ha.width,ha.lower.trans (by omega),ha.start.trans front,joined_top ha,
    joined_bound ha hb hz,join_cover ha hb hz hl⟩

end Turn.Join

end Directions
