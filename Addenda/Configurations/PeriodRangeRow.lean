module

public import Addenda.Configurations.PeriodRangeLocked

/-!
# A block of marked residues and one freely spaced arithmetic progression
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}
variable {X : S ⊕ Fin L → ℝ} {α : ℝ}

def origin (hs : seed S d) (L : ℕ) : ↥S ⊕ Fin L := Sum.inl ⟨0,hs.2.1⟩

def slot (hs : seed S d) (L : ℕ) (i : ℕ) : ↥S ⊕ Fin L :=
  if hi : i∈S then Sum.inl ⟨i,hi⟩ else origin hs L

def numerator (S : Finset ℕ) (L : ℕ) : ↥S ⊕ Fin L → ℕ
  | .inl i => i.val
  | .inr _ => 0

def speed (S : Finset ℕ) (L : ℕ) : ↥S ⊕ Fin L → ℝ
  | .inl _ => 0
  | .inr j => j.val+1

def initialPos (S : Finset ℕ) (d L : ℕ) (i : ↥S ⊕ Fin L) : ℝ := (numerator S L i:ℝ)/d

def block (S : Finset ℕ) (d L : ℕ) (α : ℝ) := mix (initialPos S d L) (speed S L) α

theorem left (i : S) :
    block S d L α (.inl i)=(i.val:ℝ)/d := by simp [block,mix,initialPos,numerator,speed]

theorem right (i : Fin L) :
    block S d L α (.inr i)=α*(i.val+1) := by simp [block,mix,initialPos,numerator,speed]

theorem row_marked (hs : seed S d) (L : ℕ) (α : ℝ) :
    marks (origin hs L) (block S d L α) S d (slot hs L) := by
  have hd : d∉S := fun h => (lt_irrefl _) (hs.lt h)
  exact ⟨by simp [slot,hs.2.1,origin],by simp [slot,hd],fun i hi => by
    simp only [slot,dite_eq_left hi,left]⟩

theorem row_inj (hs : seed S d) (hh : good (initialPos S d L) (speed S L) α) :
    Function.Injective (block S d L α) := by
  apply hh.inj
  have hd : (d:ℝ)≠0 := by exact_mod_cast hs.pos.ne'
  rintro (i|i) (j|j) he ht
  · simp only [initialPos,numerator,div_left_inj₀ hd,Nat.cast_inj] at he
    exact congrArg Sum.inl (Subtype.ext he)
  · simp [speed] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) j.val]
  · simp [speed] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  simp only [speed,add_left_inj,Nat.cast_inj] at ht
  exact congrArg Sum.inr (Fin.ext ht)

end PeriodRange

end Directions
