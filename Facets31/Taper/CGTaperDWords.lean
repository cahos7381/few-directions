/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Canonical words in a sum of copies of a finite set, with an arbitrary initial set. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open scoped Pointwise

abbrev Word (d : ℕ) := Fin (d+1) → ℕ

variable {G : Type*} [AddCommGroup G] {d h : ℕ} {b : Fin (d+1) → G}
    {X : Finset G} {x y : G} {a : Word d} {i : Fin (d+1)}

def words (d h : ℕ) : Finset (Word d) :=
  (Fintype.piFinset (fun _ : Fin (d+1) => range (h+1))).filter (fun a => ∑ i,a i=h)

theorem mem_words : a∈words d h ↔ ∑ i,a i=h := by
  rw [words,mem_filter]
  refine and_iff_right_of_imp ?_
  intro he
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range,←he]
  exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))

def value (b : Fin (d+1) → G) (a : Word d) := ∑ i, a i • b i

def piece (b : Fin (d+1) → G) (h : ℕ) : Finset G :=
  (words d h).image (value b)

def unit (i : Fin (d+1)) : Word d := Pi.single i 1

theorem sum_unit (a : Word d) (i : Fin (d+1)) :
    ∑ j,(a+unit i) j = (∑ j,a j)+1 := by
  simp [unit,Pi.single_apply,sum_add_distrib]

theorem value_unit (b : Fin (d+1) → G) (a : Word d) (i : Fin (d+1)) :
    value b (a+unit i) = value b a + b i := by
  simp [value,unit,Pi.single_apply,add_smul,sum_add_distrib,ite_smul]

theorem peel (hi : 0<a i) : a-unit i+unit i=a := by
  funext j
  change a j-unit i j+unit i j=a j
  apply Nat.sub_add_cancel
  by_cases he : j=i
  · subst j
    simpa [unit] using (show 1≤a i from hi)
  simp [unit,he]

theorem piece_step (hx : x∈piece b h) (i : Fin (d+1)) : x+b i ∈ piece b (h+1) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a+unit i,mem_words.mpr (by rw [sum_unit,mem_words.mp ha]),value_unit ..⟩

theorem piece_zero (b : Fin (d+1) → G) : piece b 0={0} := by
  ext y
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have h' : a=0 := by
      funext i
      change a i=0
      exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (mem_words.mp ha).le)
    simp [h',value]
  rintro rfl
  exact mem_image.mpr ⟨0,mem_words.mpr (by simp),by simp [value]⟩

def Represents (b : Fin (d+1) → G) (X : Finset G) (h : ℕ) (y : G) (a : Word d) :=
  a∈words d h ∧ y-value b a∈X

theorem Represents.step (ha : Represents b X h y a) (i : Fin (d+1)) :
    Represents b X (h+1) (y+b i) (a+unit i) := by
  refine ⟨mem_words.mpr (by rw [sum_unit,mem_words.mp ha.1]),?_⟩
  rw [value_unit,add_sub_add_right_eq_sub]
  exact ha.2

theorem Represents.back (ha : Represents b X (h+1) y a) (hi : 0<a i) :
    Represents b X h (y-b i) (a-unit i) := by
  have hs := sum_unit (a-unit i) i
  have hv := value_unit b (a-unit i) i
  rw [peel hi,mem_words.mp ha.1] at hs
  rw [peel hi] at hv
  refine ⟨mem_words.mpr (Nat.add_right_cancel hs.symm),?_⟩
  rw [sub_sub,add_comm (b i),←hv]
  exact ha.2

theorem mem_piece_add : y∈X+piece b h ↔ ∃ a, Represents b X h y a := by
  rw [Finset.mem_add]
  constructor
  · rintro ⟨x,hx,t,ht,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact ⟨a,ha,by rwa [add_sub_cancel_right]⟩
  rintro ⟨a,ha,hx⟩
  exact ⟨_,hx,_,mem_image_of_mem _ ha,sub_add_cancel ..⟩

def Canonical (b : Fin (d+1) → G) (X : Finset G) (h : ℕ) (y : G) (a : Word d) :=
  Represents b X h y a ∧ ∀ a', Represents b X h y a' → toLex a ≤ toLex a'

theorem canonical_exists (hy : y∈X+piece b h) : ∃ a, Canonical b X h y a := by
  let A := ((words d h).filter (Represents b X h y)).image toLex
  have hm (a : Word d) : toLex a ∈ A ↔ Represents b X h y a := by
    simp [A,Represents]
  obtain ⟨a,ha⟩ := mem_piece_add.mp hy
  have hn : A.Nonempty := ⟨_,(hm a).mpr ha⟩
  refine ⟨ofLex (A.min' hn),(hm _).mp (by simpa using min'_mem A hn),?_⟩
  intro a' ha'
  simpa using min'_le A _ ((hm a').mpr ha')

theorem Canonical.delete (hy : Canonical b X (h+1) y a) (hi : 0<a i) {a' : Word d}
    (hx : Canonical b X h (y-b i) a') :
    a=a'+unit i := by
  have h1 := hx.2 _ (hy.1.back hi)
  have h2 := hx.1.step i
  rw [sub_add_cancel] at h2
  have h3 := add_le_add_left h1 (toLex (unit i))
  rw [←toLex_add,←toLex_add,peel hi] at h3
  exact toLex.injective (le_antisymm (hy.2 _ h2) h3)

end TaperD

end ComplexGap

end Directions.Critical
