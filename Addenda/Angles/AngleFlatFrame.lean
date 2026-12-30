module

public import Addenda.Angles.AngleFlatIndex

/-!
# Maximal independent comparison rows completed by incidence rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}

def frame (P : Finset (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ)
    (s : Finset (Fin n)) :=
  A.det≠0 ∧ (∀ i∈s,A i∈P) ∧ ∀ i∉s,edge (A i)

def ranks (P : Finset (Fin n → ℤ)) :=
  (range (n+1)).filter fun r => ∃ A s,frame P A s ∧ s.card=r

theorem rank_mem : r∈ranks P ↔ ∃ A s, frame P A s ∧ s.card=r := by
  rw [ranks,mem_filter,mem_range,Nat.lt_succ_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨A,s,_,rfl⟩
  simpa using card_le_univ s

theorem axis_spike (i : Fin n) : spike (Pi.single i 1) := by
  intro j hj
  have hi : j=i := by_contra fun hn => hj (Pi.single_eq_of_ne hn _)
  subst j
  exact ⟨Pi.single_eq_same _ _,fun k hk => Pi.single_eq_of_ne hk _⟩

theorem ranks_nonempty (P : Finset (Fin n → ℤ)) : (ranks P).Nonempty := by
  refine ⟨0,rank_mem.mpr ⟨1,∅,⟨by simp,by simp,?_⟩,rfl⟩⟩
  intro i _
  refine ⟨_,_,axis_spike i,spike_zero,?_⟩
  ext j
  by_cases h : j=i <;> simp [Matrix.one_apply,h,Ne.symm]

def rank (P : Finset (Fin n → ℤ)) := (ranks P).max' (ranks_nonempty P)

def full (P : Finset (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ)
    (s : Finset (Fin n)) := frame P A s ∧ s.card=rank P

theorem complete (P : Finset (Fin n → ℤ)) : ∃ A s,full P A s :=
  rank_mem.mp (max'_mem _ (ranks_nonempty P))

theorem rank_le (P : Finset (Fin n → ℤ)) : rank P≤n := by
  obtain ⟨A,s,_,he⟩ := complete P
  rw [←he]
  simpa using card_le_univ s

theorem frame.le (ha : frame P A s) : s.card≤rank P :=
  le_max' _ _ (rank_mem.mpr ⟨_,_,ha,rfl⟩)

end AngleFlat

end Directions
