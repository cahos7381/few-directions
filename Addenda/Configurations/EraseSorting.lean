module

public import Addenda.Configurations.EraseRecord

/-!
# Uniqueness of a sorted witness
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
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

open Packing

variable {r s : Row} {q : ℕ}

theorem in_list (hz : IsPrimitiveRoot z h) (hr : ok h q r = true) (hn : n < h) :
    z^n ∈ points z r ↔ occurs n r = true := by
  rcases r with ⟨i,j,k,l⟩
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨hi,hj,hk,hl⟩ := hr.1
  have inj {m : ℕ} (hm : m < h) : z^n = z^m ↔ n = m :=
    ⟨hz.pow_inj hn hm,congrArg _⟩
  simp only [points,quad,mem_insert,mem_singleton,occurs,Bool.or_eq_true,beq_iff_eq,
    inj (m := i) (by omega),inj (m := j) (by omega),inj (m := k) (by omega),inj hl,or_assoc]

theorem valid (spec : Spec h q) (hz : IsPrimitiveRoot z h) (hr : ok h q r = true) :
    points z r ∈ tests (roots h) z := by
  rcases r with ⟨i,j,k,l⟩
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨hi,hj,hk,hl⟩ := hr.1
  exact (accepted spec hz hi hj hk hl).mp hr.2

theorem unique (hz : IsPrimitiveRoot z h) (hr : ok h q r = true) (hs : ok h q s = true)
    (he : points z r = points z s) : r = s := by
  have hx (n) (hn : n < h) : occurs n r = true ↔ occurs n s = true := by
    rw [←in_list hz hr hn,←in_list hz hs hn,he]
  rcases r with ⟨i,j,k,l⟩
  rcases s with ⟨a,b,c,d⟩
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨hi,hj,hk,hl⟩ := hr.1
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨ha,hb,hc,hd⟩ := hs.1
  simp only [occurs,Bool.or_eq_true,beq_iff_eq] at hx
  have h₁ := hx i (by omega)
  have h₂ := hx j (by omega)
  have h₃ := hx k (by omega)
  have h₄ := hx l hl
  grind

end Deletion
end Triple

end Trace

end Directions
