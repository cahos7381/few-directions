/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertVector
public import Critical31.Mixed.MixedWindow

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

variable {r m : List ℕ} {i j : ℕ}

theorem outside (hi : r.length ≤ i) : n r i = 0 := by
  rw [n,List.getElem?_eq_none hi]
  rfl

theorem nz (hi : 0 < n r i) : i < r.length := by
  by_contra! h
  rw [outside h] at hi
  exact lt_irrefl _ hi

def bump (r : List ℕ) (j : ℕ) : List ℕ :=
  if j = r.length then r ++ [1] else r.set j (n r j + 1)

theorem length_bump (r : List ℕ) (j : ℕ) :
    (bump r j).length = if j = r.length then r.length+1 else r.length := by
  unfold bump
  split <;> simp

theorem n_bump (hj : j ≤ r.length) (i : ℕ) :
    n (bump r j) i = if i=j then n r j + 1 else n r i := by
  unfold bump
  by_cases h : j = r.length
  · subst j
    rw [ite_eq_left rfl]
    rcases lt_trichotomy i r.length with hi|rfl|hi
    · rw [ite_eq_right hi.ne,n,List.getElem?_append_left hi]
      rfl
    · rw [ite_eq_left rfl,outside le_rfl,n,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    rw [ite_eq_right hi.ne',outside (by simp;omega),outside hi.le]
  rw [ite_eq_right h]
  by_cases he : i = j
  · subst i
    rw [ite_eq_left rfl,n,List.getElem?_set_self (by omega : j < r.length)]
    rfl
  rw [ite_eq_right he,n,List.getElem?_set_ne (Ne.symm he)]
  rfl

theorem first (hr : MixedPrefix r m) (ha : n r 0 < n m 0) : MixedPrefix (bump r 0) m := by
  have hl := hr.two
  have h : (bump r 0).length = r.length := by rw [length_bump,ite_eq_right (by omega)]
  refine ⟨by omega,h.trans_le hr.length,?_,?_,?_⟩
  · intro i hi
    rw [n_bump (Nat.zero_le _)]
    split
    · omega
    exact hr.pos i (by omega)
  · intro i hi
    rw [n_bump (Nat.zero_le _)]
    split
    · subst i; exact ha
    exact hr.le i (by omega)
  intro i hi hj
  rw [n_bump (Nat.zero_le _),ite_eq_right hi.ne']
  exact hr.same i hi (by omega)

theorem fresh (hr : MixedPrefix r m)
    (hpos : ∀ i, i < m.length → 0 < n m i)
    (hl : r.length < m.length) (ha : n r (r.length-1) = n m (r.length-1)) :
    MixedPrefix (bump r r.length) m := by
  have h : (bump r r.length).length = r.length+1 := by rw [length_bump,ite_eq_left rfl]
  have htwo := hr.two
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro i hi
    rw [n_bump le_rfl]
    split
    · omega
    exact hr.pos i (by omega)
  · intro i hi
    rw [n_bump le_rfl]
    split
    · subst i
      rw [outside le_rfl]
      exact hpos _ hl
    exact hr.le i (by omega)
  intro i hi hj
  rw [n_bump le_rfl,ite_eq_right (by omega)]
  rcases eq_or_ne i (r.length-1) with rfl|he
  · exact ha
  exact hr.same i hi (by omega)

theorem longer (hr : MixedPrefix r m)
    (ha : n r (r.length-1) < n m (r.length-1)) :
    MixedPrefix (bump r (r.length-1)) m := by
  have hl := hr.two
  have h : (bump r (r.length-1)).length = r.length := by
    rw [length_bump,ite_eq_right (by omega)]
  refine ⟨by omega,h.trans_le hr.length,?_,?_,?_⟩
  · intro i hi
    rw [n_bump (Nat.sub_le _ _)]
    split
    · omega
    exact hr.pos i (by omega)
  · intro i hi
    rw [n_bump (Nat.sub_le _ _)]
    split
    · subst i; exact ha
    exact hr.le i (by omega)
  intro i hi hj
  rw [n_bump (Nat.sub_le _ _),ite_eq_right (by omega)]
  exact hr.same i hi (by omega)

theorem further (hr : MixedPrefix r m) (hpos : ∀ i, i < m.length → 0 < n m i)
    (h0 : n r 0 = n m 0) (hs : r.sum < m.sum) :
    MixedPrefix (bump r r.length) m ∨ MixedPrefix (bump r (r.length-1)) m := by
  have ht := hr.two
  rcases (hr.le (r.length-1) (by omega)).eq_or_lt with h|h
  · rcases hr.length.eq_or_lt with hm|hm
    · have e : r = m := by
        apply List.ext_getElem hm
        intro i hi hj
        have e : n r i = n m i := by
          rcases eq_or_ne i 0 with he|he
          · exact he.symm ▸ h0
          rcases eq_or_ne i (r.length-1) with he'|he'
          · exact he'.symm ▸ h
          exact hr.same i (by omega) (by omega)
        simpa only [n,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
          Option.getD_some] using e
      exact False.elim (hs.ne (congrArg List.sum e))
    exact Or.inl (fresh hr hpos hm h)
  exact Or.inr (longer hr h)

end Mixed

end Cert

end Directions.Critical
