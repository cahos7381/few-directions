/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeHeightSpec
public import Facets31.FreeRealSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s t : ℕ} {C : ℝ} {u : ℕ → ℕ}

open RealModel

def bend (d i : ℕ) : Point := (i, ((min i d)^2+1 : ℕ))

def bent (d s : ℕ) := (range (s+1)).image (bend d)

theorem bent_card (d s : ℕ) : (bent d s).card=s+1 := by
  rw [bent,card_image_of_injective,card_range]
  exact fun _ _ he => Nat.cast_injective (congrArg Prod.fst he : (_:ℂ)=_)

theorem bent_heights (hs : d≤s) : (heights (bent d s)).card=d+1 := by
  let h : ℕ → ℂ := fun i => ((i^2 + 1:ℕ) : ℂ)
  have he : heights (bent d s)=(range (d+1)).image h := by
    ext x
    rw [heights,bent,image_image]
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨min i d,mem_range.mpr (by omega),rfl⟩
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp hi
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by simp [h,bend,min_eq_left (by omega : i≤d)]⟩
  rw [he,card_image_of_injective,card_range]
  exact fun _ _ hh => (Nat.pow_left_inj (by decide : 2≠0)).mp
    (Nat.add_right_cancel (Nat.cast_injective (R:=ℂ) hh))

theorem bent_real (d s : ℕ) : RealTemplate (bent d s) ∧ ∀ w∈bent d s,0<w.2.re := by
  constructor
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    simp only [bend,Complex.natCast_im,and_self]
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  simp only [bend,Complex.natCast_re]
  positivity

theorem bent_nonflat (hd : 1≤d) (hs : 2≤s) : ¬Flat (bent d s) := by
  intro hf
  have h (i : ℕ) (hi : i≤2) : bend d i ∈ bent d s :=
    mem_image_of_mem _ (mem_range.mpr (by omega))
  have he := hf _ (h 0 (by decide)) _ (h 1 (by decide)) _ (h 2 (by decide))
  by_cases he' : d=1
  · subst d; norm_num [determinant,bend] at he
  norm_num [determinant,bend,min_eq_left hd,min_eq_left (by omega : 2≤d)] at he



theorem bent_admissible (hd : 1≤d) (hs : 2≤s) : Admissible (bent d s) := by
  have hn := bent_nonflat hd hs
  unfold Flat at hn
  push Not at hn
  refine ⟨?_,?_,hn⟩
  · intro w hw he
    have := (bent_real d s).2 w hw
    simp [he] at this
  refine ⟨bend d 1,mem_image_of_mem _ (mem_range.mpr (by omega)),
      bend d 0,mem_image_of_mem _ (mem_range.mpr (by omega)),expanding ?_⟩
  norm_num [bend,min_eq_left hd]

theorem algebraic_zero (he : ∀ z∈T,z.2≠0) (hh : (heights T).card≤d+1) (hd : 1≤d)
    (ha : ∀ x∈T, ∀ y∈T, IsAlgebraic ℚ (x.2/y.2)) : limitAt T d 0 := by
  apply height_zero he hh hd
  rintro ⟨ht,hl⟩
  obtain ⟨_,p,z,q,h⟩ := at_top_order ht hh hl
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨w,hw,hi⟩ := h.realized i
  apply h.independent.transcendental i
  rw [←hi]
  exact ha _ h.first _ hw

theorem bent_zero (hd : 1≤d) (hs : 2≤s) (hh : d≤s) :
    limitAt (bent d s) d 0 := by
  apply algebraic_zero (bent_admissible hd hs).external (bent_heights hh).le hd
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  simpa only [bend,Rat.cast_div,Rat.cast_natCast] using isAlgebraic_ratCast ℚ (A:=ℂ)
    (((min i d)^2 + 1:ℕ)/(((min j d)^2 + 1:ℕ):ℚ))

end Free

end Levels

end ComplexGap

end Directions.Critical
