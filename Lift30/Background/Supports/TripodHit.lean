module

public import Lift30.Background.Supports.TripodGaps

/-!
# Exact conditions for the three isolated sums to be new labels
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
def First (N t a b c : ℕ) :=
  a+b<c ∨ c+t≤a+b ∧ a+b≤N ∨ N+2*t-2≤a+b

def Second (N t a c : ℕ) :=
  a+c≤N ∨ N+2*t-2≤a+c

def Third (N t a b c : ℕ) :=
  b+c≤N ∨ N+2*t-2≤b+c ∧ b+c<N+a ∨ N+a+t≤b+c

namespace Frame
variable (f : Frame N t a b c)
include f

theorem in_gap (hg : IsPrimitiveRoot g N) (hi : 1 ≤ i) (hj : i<2*N) :
    g^i∉(packed t a b c).image (g^·) ↔
      i∈gaps N t a b c ∨ N < i ∧ i-N∈gaps N t a b c := by
  rw [f.clip_image hg,f.gaps_eq]
  have he (j : ℕ) (h : j∈Icc 1 N) :
      g^j∈(packed t a b c ∩ Icc 1 N).image (g^·) ↔ j∈packed t a b c := by
    refine ⟨?_,fun hv => mem_image_of_mem _ (mem_inter.mpr ⟨hv,h⟩)⟩
    intro hx
    obtain ⟨u,hu,he⟩ := mem_image.mp hx
    have hq : u=j := inj_interval hg le_rfl (mem_inter.mp hu).2 h he
    exact hq ▸ (mem_inter.mp hu).1
  by_cases hh : i≤N
  · rw [he i (mem_Icc.mpr ⟨hi,hh⟩)]
    simp [mem_sdiff,show i∈Icc 1 N from mem_Icc.mpr ⟨hi,hh⟩,hh.not_gt]
  have hq : g^i=g^(i-N) := by
    rw [pow_sub₀ _ (hg.ne_zero f.hp.ne') (by omega),hg.pow_eq_one,inv_one,mul_one]
  rw [hq,he _ (mem_Icc.mpr (by omega))]
  simp [mem_sdiff,show i∉Icc 1 N from fun h => hh (mem_Icc.mp h).2,
    show i-N∈Icc 1 N from mem_Icc.mpr (by omega),lt_of_not_ge hh]

theorem hit₁ (hg : IsPrimitiveRoot g N) :
    g^(a+b)∉(packed t a b c).image (g^·) ↔ First N t a b c := by
  have ⟨ht,hN,ha,hb,hc,hn⟩ := f
  rw [f.in_gap hg (by omega) (by omega),gaps_mem,gaps_mem,First]
  omega

theorem hit₂ (hg : IsPrimitiveRoot g N) :
    g^(a+c)∉(packed t a b c).image (g^·) ↔ Second N t a c := by
  have ⟨ht,hN,ha,hb,hc,hn⟩ := f
  rw [f.in_gap hg (by omega) (by omega),gaps_mem,gaps_mem,Second]
  omega

theorem hit₃ (hg : IsPrimitiveRoot g N) :
    g^(b+c)∉(packed t a b c).image (g^·) ↔ Third N t a b c := by
  have ⟨ht,hN,ha,hb,hc,hn⟩ := f
  rw [f.in_gap hg (by omega) (by omega),gaps_mem,gaps_mem,Third]
  omega

end Frame

end Turn.Three

end Directions
