/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedGeometry
public import Critical31.Spokes.CentrexCircle

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

theorem n_drop (m : List ℕ) (k i : ℕ) : n (m.drop k) i = n m (k+i) := by
  rw [n,n,List.getElem?_drop]

theorem n_append {m : List ℕ} {i : ℕ} (hi : i < m.length) (r : List ℕ) :
    n (m++r) i = n m i := by rw [n,n,List.getElem?_append_left hi]

theorem n_end (m : List ℕ) (a : ℕ) : n (m++[a]) m.length = a := by
  simp [n]

theorem n_replace {m : List ℕ} {i : ℕ} (hi : i < m.length-1) (a : ℕ) :
    n (m.dropLast++[a]) i = n m i := by
  rw [n_append (by rwa [List.length_dropLast]),n,n,List.getElem?_dropLast,ite_eq_left hi]

theorem n_replace_last (m : List ℕ) (a : ℕ) :
    n (m.dropLast++[a]) (m.length-1) = a := by
  rw [←List.length_dropLast,n_end]

theorem n_sum (m : List ℕ) : m.sum = ∑ i ∈ range m.length, n m i := by
  induction m with
  | nil => simp
  | cons a m ih =>
    rw [List.sum_cons,List.length_cons,sum_range_succ',add_comm a,ih]
    rfl

theorem n_sum_tail {m : List ℕ} (h : 0 < m.length) :
    m.sum = n m 0 + ∑ i ∈ range (m.length-1), n m (i+1) := by
  have he := sum_range_succ' (n m) (m.length-1)
  rw [Nat.sub_add_cancel h] at he
  rw [n_sum,he,add_comm]

theorem n_sum_last {m : List ℕ} (h : 0 < m.length) : m.sum = m.dropLast.sum + n m (m.length-1) := by
  have hn : m ≠ [] := by intro he;rw [he] at h; exact (lt_irrefl _ h)
  have he := congrArg List.sum (List.dropLast_append_getLast hn)
  rw [List.sum_append,List.sum_singleton,List.getLast_eq_getElem] at he
  rw [n,List.getElem?_eq_getElem (by omega)]
  exact he.symm

namespace IndexedSpokes

variable (C : IndexedSpokes)

def mass (l : ℤ) := ∑ i ∈ range C.s, C.d (l+i)

theorem mass_next (l : ℤ) : C.mass (l+1) = C.mass l := by
  have h := sum_range_succ (fun i : ℕ => C.d (l+i)) C.s
  rw [sum_range_succ',C.d_period,Nat.cast_zero,add_zero] at h
  simp only [Nat.cast_succ,←add_assoc,add_right_comm l _ (1:ℤ)] at h
  exact Nat.add_right_cancel h

theorem mass_weight (l : ℤ) : C.mass l = C.weight := by
  induction l using Int.induction_on with
  | zero => simp [weight,mass]
  | succ i ih => exact (C.mass_next _).trans ih
  | pred i ih =>
    have he := C.mass_next (-(i:ℤ)-1)
    rw [sub_add_cancel] at he
    exact he.symm.trans ih

theorem weight_start (l : ℤ) :
    C.weight = C.d l + ∑ i ∈ range (C.s-1), C.d (l+((i+1:ℕ):ℤ)) := by
  have := C.two
  have h := sum_range_succ' (fun i : ℕ => C.d (l+i)) (C.s-1)
  rw [Nat.sub_add_cancel (show 1 ≤ C.s by omega),Nat.cast_zero,add_zero,add_comm] at h
  rw [← C.mass_weight l,mass,h]

namespace Span

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool} (W : C.Span l m f)
include W

theorem closed_sum (hl : m.length = C.s) (he : n m (m.length-1) = C.d (l+((m.length-1:ℕ):ℤ))) :
    m.sum + C.d l = C.weight + n m 0 := by
  have hm := W.two
  have ht : ∑ i ∈ range (m.length-1), n m (i+1) =
      ∑ i ∈ range (C.s-1), C.d (l+((i+1:ℕ):ℤ)) := by
    rw [←hl]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    by_cases h : i+1=m.length-1
    · rwa [h]
    exact W.eq _ (by omega) (Or.inl (by omega))
  rw [n_sum_tail (by omega),ht,C.weight_start l]
  omega

theorem drop (k : ℕ) (hk : k+1 < m.length) (hf : 0 < k ∨ f=true) :
    C.Span (l+k) (m.drop k) true where
  two := by rw [List.length_drop];omega
  len := by rw [List.length_drop];have := W.len;omega
  pos := by
    intro i hi
    rw [List.length_drop] at hi
    rw [n_drop]
    exact W.pos _ (by omega)
  le := by
    intro i hi
    rw [List.length_drop] at hi
    have he := W.le (k+i) (by omega)
    rw [Nat.cast_add,←add_assoc] at he
    rwa [n_drop]
  eq := by
    intro i hi _
    rw [List.length_drop] at hi
    have hh : 0 < k+i ∨ f=true := hf.imp (by omega) id
    have he := W.eq (k+i) (by omega) hh
    rw [n_drop,he,Nat.cast_add,←add_assoc]

end Span

end IndexedSpokes

end Directions.Critical
