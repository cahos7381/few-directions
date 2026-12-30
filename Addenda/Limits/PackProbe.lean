module

public import Addenda.Limits.PackPair

/-!
# The arithmetic predicate for one increasing quadruple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

def row (i j k l : ℕ) : List ℕ :=
  [i+1,j+1,k+1,l+1,i+j+k,i+j+l,i+k+l,j+k+l]

def poly (i j k l : ℕ) : ℕ :=
  64^i * (64 + 64^(j+k) + 64^(j+l) + 64^(k+l)) +
  (64^(j+1) + 64^(k+1) + 64^(l+1) + 64^(j+k+l))

def probe (h t i j k l : ℕ) : Bool :=
  poly i j k l * weight (h/2) (h/3) (h/t) % (64^h-1) == 0 &&
    checkPair h i j && checkPair h i k && checkPair h i l

theorem integer (i j k l : ℕ) : poly i j k l = evalAt (64:ℕ) (row i j k l) := by
  simp only [poly,row,evalAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pow_add,pow_one]
  ring

theorem complex (i j k l : ℕ) (z : ℂ) :
    evalAt z (row i j k l) = vertexSum (z^i) (z^j) (z^k) (z^l) z := by
  simp only [row,evalAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,vertexSum,pow_add,pow_one]
  ring

def quad (z : ℂ) (i j k l : ℕ) : Finset ℂ := {z^i,z^j,z^k,z^l}

theorem quad_sub (hh : 0 < h) (hz : IsPrimitiveRoot z h) (i j k l : ℕ) :
    quad z i j k l ⊆ roots h := by
  have ht (n : ℕ) : z^n ∈ roots h := by
    rw [mem_roots hh,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  exact insert_subset (ht _) (insert_subset (ht _) (insert_subset (ht _) (singleton_subset_iff.mpr (ht _))))

theorem quad_card (hz : IsPrimitiveRoot z h)
    (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) (h₄ : l < h) :
    (quad z i j k l).card = 4 := by
  have d {i j : ℕ} (hi : i < j) (hj : j < h) : z^i ≠ z^j :=
    mt (hz.pow_inj (hi.trans hj) hj) hi.ne
  simp [quad,d h₁ (by omega),d (h₁.trans h₂) (by omega),d ((h₁.trans h₂).trans h₃) h₄,
    d h₂ (by omega),d (h₂.trans h₃) h₄,d h₃ h₄]

theorem accepted (q : Spec h t) (hz : IsPrimitiveRoot z h)
    (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) (h₄ : l < h) :
    probe h t i j k l = true ↔ quad z i j k l ∈ tests (roots h) z := by
  have hs := quad_sub q.pos hz i j k l
  have hc := quad_card hz h₁ h₂ h₃ h₄
  have hu : Phase.UnitSet (quad z i j k l) := fun _ hx => roots_unit q.pos (hs hx)
  have he : quad z i j k l = {z^i,z^j,z^k,z^l} := rfl
  simp only [probe,Bool.and_eq_true,beq_iff_eq,integer,q.exact hz (show (row i j k l).length = 8 by rfl),
    complex,q.pair hz h₁ (by omega),q.pair hz (h₁.trans h₂) (by omega),
    q.pair hz ((h₁.trans h₂).trans h₃) h₄,mem_tests,hs,hc,true_and,and_assoc]
  rw [←moment_four hu hc he]
  exact and_congr_right fun hv => (nonsplit hu hc he (fun _ hx => q.avoid hz (hs hx)) hv).symm

end Packing
end Triple

end Trace

end Directions
