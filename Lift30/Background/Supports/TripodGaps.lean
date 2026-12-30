module

public import Lift30.Background.Supports.TripodLabels

/-!
# Exact cardinality of the union of the four arcs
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
def gaps (N t a b c : ℕ) := Ico (2*t-2) a ∪ Ico (a+t) b ∪ Ico (b+t) c ∪ Ico (c+t) (N+1)

def overlap (N t a b c : ℕ) :=
  (2*t-2-a)+(a+t-b)+(b+t-c)+(c+t-(N+1))

theorem gaps_mem : i∈gaps N t a b c ↔ (2*t-2≤ i ∧ i < a) ∨ (a+t≤ i ∧ i < b) ∨
    (b+t≤ i ∧ i < c) ∨ c+t≤ i ∧ i≤N := by
  simp only [gaps,mem_union,mem_Ico,or_assoc,Nat.lt_succ_iff]

namespace Frame
variable (f : Frame N t a b c)
include f

theorem gaps_eq : gaps N t a b c=Icc 1 N \ packed t a b c := by
  ext i
  rw [gaps_mem,mem_sdiff,mem_Icc,packed_mem]
  obtain ⟨ht,hN,ha,hb,hc,hn⟩ := f
  omega

theorem gap_size :
    (gaps N t a b c).card=(a-(2*t-2))+(b-(a+t))+(c-(b+t))+(N+1-(c+t)) := by
  obtain ⟨ht,hN,ha,hb,hc,hn⟩ := f
  have h₁ : Disjoint (Ico (2*t-2) a) (Ico (a+t) b) := by
    simp only [disjoint_left,mem_Ico];intro i;omega
  have h₂ : Disjoint (Ico (2*t-2) a ∪ Ico (a+t) b) (Ico (b+t) c) := by
    simp only [disjoint_left,mem_Ico,mem_union];intro i;omega
  have h₃ : Disjoint (Ico (2*t-2) a ∪ Ico (a+t) b ∪ Ico (b+t) c) (Ico (c+t) (N+1)) := by
    simp only [disjoint_left,mem_Ico,mem_union];intro i;omega
  rw [gaps,card_union_of_disjoint h₃,card_union_of_disjoint h₂,card_union_of_disjoint h₁]
  simp only [Nat.card_Ico]

theorem clip_size : (packed t a b c ∩ Icc 1 N).card+overlap N t a b c=5*t-3 := by
  have hv := card_sdiff_add_card_inter (Icc 1 N) (packed t a b c)
  rw [←f.gaps_eq,f.gap_size,inter_comm,Nat.card_Icc] at hv
  unfold overlap
  have := f.length
  omega

theorem clip_image (hg : IsPrimitiveRoot g N) :
    (packed t a b c).image (g^·)= (packed t a b c ∩ Icc 1 N).image (g^·) := by
  refine Subset.antisymm ?_ (image_mono _ inter_subset_left)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := packed_mem.mp hi
  obtain ⟨ht,hN,ha,hb,hc,hn⟩ := f
  by_cases hv : i≤N
  · exact mem_image_of_mem _ (mem_inter.mpr ⟨hi,mem_Icc.mpr (by omega)⟩)
  refine mem_image.mpr ⟨i-N,mem_inter.mpr ⟨packed_mem.mpr (by omega),
    mem_Icc.mpr (by omega)⟩,?_⟩
  rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),hg.pow_eq_one,inv_one,mul_one]

theorem arc_size (hg : IsPrimitiveRoot g N) :
    ((packed t a b c).image (g^·)).card+overlap N t a b c=5*t-3 := by
  rw [f.clip_image hg,card_image_of_injOn ((inj_interval hg le_rfl).mono inter_subset_right)]
  exact f.clip_size

end Frame

end Turn.Three

end Directions
