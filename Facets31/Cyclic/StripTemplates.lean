/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripIndependent
public import Profile31.CGRealMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

namespace Spectrum

/-! A family with two to three heights. Its horizontal coordinates are
integers, and even a fixed positive transcendental real base suffices. -/

open GrowthTypes IntermediateField
variable {d m : ℕ} {x : ℂ} {p : Point}

def O : Point := (0,1)
def Z (x : ℂ) (d : ℕ) : Point := (0,x^d)
def W (x : ℂ) (j : ℕ) : Point := (j,x)
def points (x : ℂ) (d m : ℕ) : Finset Point :=
  insert O (insert (Z x d) ((Icc 1 m).image (W x)))

theorem cases (hp : p∈points x d m) :
    p=O ∨ p=Z x d ∨ ∃ j : ℕ, 1≤j ∧ j≤m ∧ p=W x j := by
  simpa only [points,mem_insert,mem_image,mem_Icc,and_assoc,eq_comm (a:=p)] using hp

theorem origin (x : ℂ) (d m : ℕ) : O∈points x d m := mem_insert_self ..

theorem endpt (x : ℂ) (d m : ℕ) : Z x d ∈ points x d m :=
  mem_insert_of_mem (mem_insert_self ..)

theorem first (x : ℂ) (d : ℕ) (hm : 0<m) : W x 1 ∈ points x d m :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_Icc.mpr ⟨by decide,hm⟩)))

theorem cardinal (hd : 0<d) (hx : Infinite x) :
    (points x d m).card = m+2 := by
  have h (y : ℂ) : ((0,y) : Point) ∉ (Icc 1 m).image (W x) := by
    intro hh
    obtain ⟨j,hj,he⟩ := mem_image.mp hh
    have hz : (j:ℂ)=0 := congrArg Prod.fst he
    have := (mem_Icc.mp hj).1
    norm_cast at hz
    omega
  have hn : O ∉ insert (Z x d) ((Icc 1 m).image (W x)) := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun he => hx d hd (congrArg Prod.snd he.symm),h _⟩
  have hi : Function.Injective (W x) := by
    intro i j he
    exact_mod_cast (show (i:ℂ) = (j:ℂ) from congrArg Prod.fst he)
  rw [points,card_insert_of_notMem hn,Z,card_insert_of_notMem (h (x^d)),
    card_image_of_injective _ hi,Nat.card_Icc]
  omega

theorem external (hx : x≠0) : ∀ p∈points x d m, p.2≠0 := by
  intro p hp
  rcases cases hp with rfl|rfl|⟨_,_,_,rfl⟩
  · exact one_ne_zero
  · exact pow_ne_zero _ hx
  exact hx

theorem real (t : ℝ) (d m : ℕ) (ht : 0<t) :
    RealModel.RealTemplate (points (t:ℂ) d m) ∧ ∀ p∈points (t:ℂ) d m, 0<p.2.re := by
  have hh (p : Point) (hp : p∈points (t:ℂ) d m) : (p.1.im=0 ∧ p.2.im=0) ∧ 0<p.2.re := by
    rcases cases hp with rfl|rfl|⟨_,_,_,rfl⟩
    · simp [O]
    · simp [Z,←Complex.ofReal_pow,pow_pos ht]
    simp [W,ht]
  exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2⟩


end Spectrum

end Strip

end Levels

end ComplexGap

end Directions.Critical
