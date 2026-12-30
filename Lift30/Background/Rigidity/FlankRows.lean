module

public import Lift30.Background.Rigidity.FlankArc

/-!
# Intervals of sums for one and two outlying vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def shape (t b c : ℕ) := insert c (insert b (range t))

def band (b t : ℕ) := Icc b (b+t-1)

theorem band_eq (hb : 0<b) : (range t).image (b+·)=band b t := by
  ext n
  rw [band,mem_image,mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_range] at hi
    omega
  exact fun h => ⟨n-b,mem_range.mpr (by omega),by omega⟩

theorem one_row (ht : 2≤t) (hb : t≤b) (hc : b≤2*t-2) :
    sums (insert b (range t))=Icc 1 (b+t-1) := by
  rw [sums_insert (by simp [hb]),Run.interval ht,band_eq (by omega)]
  ext i
  simp only [band,mem_union,mem_Icc]
  omega

theorem size (hb : t≤b) (hc : b<c) : (shape t b c).card=t+2 := by
  simp [shape,hb,show t≤c by omega,hc.ne']

theorem inside (hc : b<c) (hh : c<N) (hb : t≤b) : shape t b c⊆range N := by
  rw [shape,insert_subset_iff,insert_subset_iff,mem_range,mem_range]
  exact ⟨hh,by omega,range_mono (by omega)⟩

theorem all_rows (ht : 2≤t) (hb : t≤b) (hc : b<c) :
    sums (shape t b c)=insert (b+c) (Icc 1 (2*t-3) ∪ band b t ∪ band c t) := by
  rw [shape,sums_insert (by simp [hc.ne',show t≤c by omega]),image_insert,
    sums_insert (by simp [hb]),Run.interval ht,band_eq (by omega),band_eq (by omega),
    add_comm c b,union_insert]

theorem close_rows (ht : 2≤t) (hb : t≤b) (hb' : b≤2*t-2) (hc : b<c) (hc' : c≤b+t) :
    sums (shape t b c)=insert (b+c) (Icc 1 (c+t-1)) := by
  rw [all_rows ht hb hc]
  congr 1
  ext i
  simp only [band,mem_union,mem_Icc]
  omega

theorem two_count (ht : 2≤t) (hb : t≤b) (hb' : b≤2*t-2) (hc : b<c) (hc' : c≤b+t)
    (hN : c+t-1≤N) (hg : IsPrimitiveRoot g N) :
    (lines ((shape t b c).image (g^·))).card=if b+c≤N then c+t else c+t-1 := by
  obtain ⟨-,-,he⟩ := bounded (by omega) hg (inside hc (by omega) hb)
  rw [he,close_rows ht hb hb' hc hc',image_insert]
  have hn := interval_mem (i:=b+c) hg hN (by omega) (by omega)
  split
  · rw [card_insert_of_notMem (mt hn.mp (by omega)),interval_size hg hN]
    omega
  rw [insert_eq_of_mem (hn.mpr (by omega)),interval_size hg hN]

end Turn.Flank

end Directions
