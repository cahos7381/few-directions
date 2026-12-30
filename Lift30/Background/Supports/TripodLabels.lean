module

public import Lift30.Background.Results.JamisonFlank

/-!
# Three vertices outside an initial run
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Three

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
structure Frame (N t a b c : ℕ) : Prop where
  length : 3≤t
  order : 2*t+3≤N
  first : t≤a
  middle : a<b
  last : b<c
  upper : c<N

def indices (t a b c : ℕ) := insert c (shape t a b)

def sample (g : ℂ) (t a b c : ℕ) := (indices t a b c).image (g^·)

def packed (t a b c : ℕ) := Base t a b ∪ Flank.band c t

theorem packed_mem : i∈packed t a b c ↔ (1 ≤ i ∧ i≤2*t-3) ∨ (a≤ i ∧ i≤a+t-1) ∨
    (b≤ i ∧ i≤b+t-1) ∨ c≤ i ∧ i≤c+t-1 := by
  simp only [packed,mem_union,base_mem,Flank.band,mem_Icc,or_assoc]

namespace Frame
variable (f : Frame N t a b c)
include f

theorem hp : 0<N := by have := f.order;omega

theorem inside : indices t a b c⊆range N :=
  insert_subset_iff.mpr ⟨mem_range.mpr f.upper,Flank.inside f.middle (f.last.trans f.upper) f.first⟩

theorem tail : c∉shape t a b := by
  have hv := f.first.trans_lt (f.middle.trans f.last)
  simp [shape,f.last.ne',(f.middle.trans f.last).ne',hv.le]

theorem data (hg : IsPrimitiveRoot g N) :
    sample g t a b c⊆roots N ∧ arc g t⊆sample g t a b c ∧
    (sample g t a b c).card=t+3 := by
  obtain ⟨hc,hs,-⟩ := bounded f.hp hg f.inside
  rw [indices,card_insert_of_notMem f.tail,Flank.size f.first f.middle] at hc
  exact ⟨hs,image_mono _ ((subset_insert ..).trans ((subset_insert ..).trans
    (subset_insert ..))),hc⟩

theorem labels :
    sums (indices t a b c)=insert (a+b) (insert (a+c) (insert (b+c) (packed t a b c))) := by
  have h := f.first.trans_lt (f.middle.trans f.last)
  rw [indices,sums_insert f.tail,base_eq f.length f.first f.middle,shape,
    image_insert,image_insert,band_eq (by omega),add_comm c b,add_comm c a]
  ext i
  simp only [mem_union,mem_insert,packed]
  tauto

end Frame

end Turn.Three

end Directions
