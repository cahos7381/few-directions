module

public import Lift30.Background.Groups.BeadMarked

/-!
# Exact number of labelled subsets, with no choice of normalization
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def labelled (l : ℕ) :=
  (powersetCard (l+1) (roots (2*l))).filter fun S => (lines S).card=2*l-2

theorem labelled_mem (hl : 4≤l) : S∈labelled l ↔ Border S (2*l) := by
  rw [labelled,mem_filter,mem_powersetCard]
  exact ⟨fun ⟨⟨h,hc⟩,hm⟩ => ⟨by omega,h,by omega,by omega⟩,
    fun e => ⟨⟨e.sub,by have := e.size;omega⟩,by have := e.count;omega⟩⟩

theorem band_form (hs : S∈band l d) : affineClass S∈sector l d := by
  obtain ⟨δ,ht,h⟩ := mem_biUnion.mp hs
  exact mem_biUnion.mpr ⟨δ,ht,marked_form h⟩

theorem labelled_eq (hl : 4≤l) : labelled l=(oddOrders l).biUnion (band l) := by
  ext S
  rw [labelled_mem hl,mem_biUnion]
  constructor
  · intro e
    obtain ⟨a,b,-,he⟩ := card_eq_two.mp e.two
    have h := with_mem.mpr ⟨e,he⟩
    obtain ⟨ha,hd⟩ := label_valid h
    have hb := square_label e (a:=b) (by simp [he])
    obtain ⟨-, -,hd',ho⟩ := odd_mem.mp hd
    refine ⟨_,hd,mem_biUnion.mpr ?_⟩
    rcases oriented hd' ho (IsPrimitiveRoot.orderOf (b/a)) with ht|ht
    · refine ⟨_,ht,mem_biUnion.mpr ⟨_,ha,?_⟩⟩
      rwa [mul_div_cancel₀ _ (unit_ne (roots_unit (by omega) ha))]
    refine ⟨_,ht,mem_biUnion.mpr ⟨_,hb,?_⟩⟩
    rw [inv_div,mul_div_cancel₀ _ (unit_ne (roots_unit (by omega) hb))]
    exact with_mem.mpr ⟨e,he.trans (pair_comm ..)⟩
  rintro ⟨d,-,hd⟩
  obtain ⟨δ,-,ht⟩ := mem_biUnion.mp hd
  obtain ⟨a,-,ha⟩ := mem_biUnion.mp ht
  exact (with_mem.mp ha).1

def labelledCount (l : ℕ) := l*∑ d∈oddOrders l, (d.totient/2)*2^(l/d-1)

theorem labelled_total (hl : 4≤l) : (labelled l).card=labelledCount l := by
  rw [labelled_eq hl,card_biUnion,labelledCount,mul_sum]
  · refine sum_congr rfl fun d hd => ?_
    rw [band_size hl hd,mul_left_comm (d.totient/2)]
  intro d hd k _ hn
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp (sector_disjoint hl hd hn) (band_form ha) (band_form hb)

end Turn.Neck

end Directions
