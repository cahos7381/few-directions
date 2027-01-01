/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedGrowth

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

abbrev Image := ℕ → ℕ → V
abbrev Table := List (List V.Lit)
abbrev Window := ℕ → ℕ → ℂ

def counts (R : Table) := R.map List.length
def line (R : Table) (i : ℕ) := R[i]?.getD []
def points (R : Table) (i a : ℕ) : V := ((line R i)[a]?.getD ⟨[],[],[]⟩).val
def put (R : Table) (j : ℕ) (z : V.Lit) : Table :=
  if j=R.length then R++[[z]] else R.set j (line R j ++ [z])

def next (r : List ℕ) (f : Image) (j : ℕ) (z : V) : Image :=
  fun i a => if i = j ∧ a = n r j then z else f i a

def Fits (w : Window) (t : ℝ) (r : List ℕ) (f : Image) :=
  ∀ i < r.length, ∀ a < n r i, (f i a).At t (w i a)

variable {r m : List ℕ} {w : Window} {f : Image} {t : ℝ} {i j a : ℕ}
  {R : Table} {z : V.Lit}

theorem line_length (R : Table) (i : ℕ) : (line R i).length = n (counts R) i := by
  rw [line,n,counts,List.getElem?_map]
  cases R[i]? <;> rfl

theorem counts_length (R : Table) : (counts R).length = R.length := List.length_map _

theorem line_put (hj : j ≤ (counts R).length) (z : V.Lit) (i : ℕ) :
    line (put R j z) i = if i=j then line R j ++ [z] else line R i := by
  rw [counts_length] at hj
  unfold put line
  by_cases h : j=R.length
  · subst j
    rw [ite_eq_left rfl,List.getElem?_eq_none le_rfl]
    rcases lt_trichotomy i R.length with hi|rfl|hi
    · rw [ite_eq_right hi.ne,List.getElem?_append_left hi]
    · rw [ite_eq_left rfl,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    rw [ite_eq_right hi.ne',List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none hi.le]
  rw [ite_eq_right h]
  by_cases he : i = j
  · subst i
    rw [ite_eq_left rfl,List.getElem?_set_self (by omega : j < R.length)]
    rfl
  rw [ite_eq_right he,List.getElem?_set_ne (Ne.symm he)]

theorem counts_put (hj : j ≤ (counts R).length) (z : V.Lit) :
    counts (put R j z) = bump (counts R) j := by
  have h : (counts (put R j z)).length = (bump (counts R) j).length := by
    rw [length_bump,counts_length,counts_length,put]
    split <;> simp
  apply List.ext_getElem h
  intro i hi hi'
  have he : n (counts (put R j z)) i = n (bump (counts R) j) i := by
    rw [← line_length,line_put hj,n_bump hj]
    split <;> simp [line_length]
  simpa only [n,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    Option.getD_some] using he

theorem Fits.next (h : Fits w t r f) (hj : j ≤ r.length) {v : V}
    (hz : v.At t (w j (n r j))) :
    Fits w t (bump r j) (Mixed.next r f j v) := by
  intro k hk b hb
  rw [n_bump hj] at hb
  unfold Mixed.next
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    exact hz
  next hn =>
    have h' : b < n r k := by split at hb <;> grind
    exact h k (nz (by omega : 0 < n r k)) b h'

theorem Fits.put (h : Fits w t (counts R) (points R))
    (hj : j ≤ (counts R).length) (hz : z.val.At t (w j (n (counts R) j))) :
    Fits w t (counts (Mixed.put R j z)) (points (Mixed.put R j z)) := by
  rw [counts_put hj]
  intro k hk b hb
  rw [n_bump hj] at hb
  rw [points,line_put hj]
  by_cases he : k = j
  · subst k
    rw [ite_eq_left rfl] at hb ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h'|rfl
    · rw [List.getElem?_append_left (by rw [line_length];exact h')]
      exact h j (nz (by omega : 0 < n (counts R) j)) b h'
    rw [← line_length,List.getElem?_append_right le_rfl,Nat.sub_self]
    rwa [← line_length] at hz
  rw [ite_eq_right he] at hb ⊢
  exact h k (nz (by omega : 0 < n (counts R) k)) b hb

end Mixed

end Cert

end Directions.Critical
