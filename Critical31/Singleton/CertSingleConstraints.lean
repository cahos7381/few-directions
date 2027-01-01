/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Singleton.CertSingleLabels

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Single

open IndexedSpokes

def data (f : ℕ → V) (m : ℕ) (exc : List ℤ) : Problem where
  pos := (List.range' 3 (m-2)).flatMap (fun j => [(f j).signY,(f (j-1)).signCross (f j)])
  neq := exc.map (fun k => Poly.X - Poly.ofInt k)
  any := (List.range' 3 (m-2)).flatMap (fun j => (List.range (j-1)).map fun i =>
    (sums f i j).map fun u => V.cross (f i + f j) u)

def four (f : ℕ → V) (m : ℕ) :=
  (V.area (f (m-3)) (f (m-2)) (f (m-1))).vanishes &&
  (V.area (f (m-2)) (f (m-1)) (f m)).vanishes

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ} {f : ℕ → V} {i m n : ℕ}
  {exc : List ℤ}

theorem data_holds (H : C.SingleWindow l w) (h : Fits w t f (m+1))
    (hm : m < 9) (he : ∀ k ∈ exc, t ≠ (k:ℝ)) : (data f m exc).Holds t := by
  constructor
  · intro a ha
    obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp ha
    have hj' := List.mem_range'.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact (h j (by omega)).yPos (H.height _ (by omega) (by omega))
    exact (h (j-1) (by omega)).detPos (h j (by omega)) (H.order _ _ (by omega) (by omega))
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,(Poly.atX t).sub (Poly.atInt t k),sub_ne_zero.mpr (he k hk)⟩
  intro L hL
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hL
  have hj' := List.mem_range'.mp hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  obtain ⟨v,hv,he⟩ := H.sums i j (by omega) (by omega)
  obtain ⟨u,hu,hu'⟩ := sums_complete h (by omega : j < m+1) hv
  exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,
    ((h i (by omega)).add (h j (by omega))).detEq hu' he⟩

theorem no_four (H : C.SingleWindow l w) (h : Fits w t f (m+1))
    (hl : 4 ≤ m) (hm : m < 9) (hc : four f m = true) : False := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  have h1 := (h (m-3) (by omega)).zeroArea (h (m-2) (by omega)) (h (m-1) (by omega)) ha
  have h2 := (h (m-2) (by omega)).zeroArea (h (m-1) (by omega)) (h m (by omega)) hb
  apply H.no_four (m-3) (by omega)
  rw [show m-3+1=m-2 by omega,show m-3+2=m-1 by omega,show m-3+3=m by omega]
  exact ⟨h1,h2⟩

abbrev Prefix := List V.Lit

def atIndex (P : Prefix) (i : ℕ) : V :=
  (P[i]?.getD ⟨[],[],[]⟩).val

def append (P : Prefix) (a : V) (i : ℕ) :=
  if i = P.length then a else atIndex P i

theorem extend {P : Prefix} (h : Fits w t (atIndex P) P.length)
    {a : V} (ha : a.At t (w P.length)) :
    Fits w t (append P a) (P.length+1) := by
  intro i hi
  by_cases he : i = P.length
  · subst i
    rw [append,ite_eq_left rfl]
    exact ha
  rw [append,ite_eq_right he]
  exact h _ (by omega)

theorem extendLit {P : Prefix} (h : Fits w t (atIndex P) P.length)
    {a : V.Lit} (ha : a.val.At t (w P.length)) :
    Fits w t (atIndex (P++[a])) (P++[a]).length := by
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  unfold atIndex
  by_cases he : i < P.length
  · rw [List.getElem?_append_left he]
    exact h _ he
  rw [List.getElem?_append_right (by omega),show i=P.length by omega,Nat.sub_self]
  exact ha

end Single

end Cert

end Directions.Critical
