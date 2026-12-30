/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticQuarterHits

/-!
# Five masks attaining the two-pole bounds
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Quarter
open scoped ComplexConjugate
variable {B₀ C₀ : Finset ℕ} {v : ℂ}

def mask (s : ℕ) : Finset ℕ :=
  (if s%2=0 then {3,6,21,24} else {3,6,21,33}) ∪
    (if s≤2 then {1,19} else ∅) ∪ (if s=0 then {2,20} else ∅)

def opposite (i : ℕ) := (i+18)%36

def paired (B : Finset ℕ) := B.filter fun i => opposite i∈B

def old (B : Finset ℕ) := labels.filter fun i => 3*i∉paired B

structure Mask (B : Finset ℕ) (s d : ℕ) : Prop where
  range : ∀ i∈B, i<36
  card : B.card=d
  front : ∀ i∈labels, 3*i∉B → 3*mate i∉B → mate i=i
  back : ∀ i∈labels, opposite (3*i)∉B → opposite (3*mate i)∉B → mate i=i
  count : 2*d+s=(old B).card+4+(paired B).card

theorem masks (hs : s≤4) : Mask (mask s) s (8-s-s%2) := by
  interval_cases s <;> constructor <;> decide

theorem triple (hw : IsPrimitiveRoot w 36) : IsPrimitiveRoot (w^3) 12 :=
  hw.pow (by decide) (by decide)

theorem back_power (hw : IsPrimitiveRoot w 36) (k : ℕ) :
    w^(opposite k)= -(w^k) := by
  have hn : w^18= -1 := by rw [show 18=3*6 by decide,pow_mul];exact half (triple hw)
  have he : w^(k+18)=w^((k+18)%36) := by
    conv => lhs;arg 2;rw [←Nat.mod_add_div (k+18) 36]
    rw [pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
  rw [opposite,←he,pow_add,hn,mul_neg_one]

theorem no_axis (hw : IsPrimitiveRoot w 36) (hk : Odd k)
    (hx : x∈Directions.roots (36*k)) : x^2≠(w^3)^3 := by
  have hh : 0<36*k := by obtain ⟨k,hk⟩ := hk;omega
  intro e
  have he := (mem_roots hh).mp hx
  rw [show 36*k=2*(18*k) by omega,pow_mul,e,←pow_mul (w^3),show 3*(18*k)=6*(9*k) by omega,
    pow_mul,half (triple hw),((by decide : Odd 9).mul hk).neg_one_pow] at he
  norm_num at he

theorem ends (hw : IsPrimitiveRoot w 36) (hk : Odd k) :
    Fu.ends (36*k) (pole (w^3))=group (w^3) labels := by
  have hh : 0<36*k := by obtain ⟨k,hk⟩ := hk;omega
  rw [←hit_labels (triple hw) hh (dvd_mul_of_dvd_left (by decide) _)]
  ext x
  simp only [Fu.ends,mem_filter,mem_hits]
  exact ⟨fun ⟨hx,hy⟩ => ⟨hx,hy,mt ((diameter (triple hw) (roots_unit hh hx)).mp)
    (no_axis hw hk hx)⟩,fun ⟨hx,hy,_⟩ => ⟨hx,hy⟩⟩

theorem rim_eq (hw : IsPrimitiveRoot w 36) (hh : 0<h) (hev : Even h)
    (hb : ∀ i∈B₀,i<36) :
    rim (Directions.roots h\group w B₀) true = Directions.roots h\group w (paired B₀) := by
  have hr {x : ℂ} : -x∈Directions.roots h ↔ x∈Directions.roots h := by
    rw [mem_roots hh,hev.neg_pow,mem_roots hh]
  have he {x} : x∈group w (paired B₀) ↔ x∈group w B₀ ∧ -x∈group w B₀ := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact ⟨mem_image_of_mem _ hi,mem_image.mpr ⟨_,hp,back_power hw _⟩⟩
    rintro ⟨hx,hx'⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [←back_power hw] at hx'
    have hp := (group_mem hw hb (show opposite i<36 from Nat.mod_lt _ (by decide))).mp hx'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hp⟩)
  ext x
  have hneg {V : Finset ℂ} : x∈V.image (-·) ↔ -x∈V := by
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      rwa [neg_neg]
    exact fun h => mem_image.mpr ⟨_,h,neg_neg x⟩
  simp only [rim,ite_true,mem_union,hneg,mem_sdiff,he,hr]
  tauto

theorem old_eq (hw : IsPrimitiveRoot w 36) (hk : Odd k) (hb : ∀ i∈B₀,i<36) :
    (rim (Directions.roots (36*k)\group w B₀) true∩Fu.ends (36*k) (pole (w^3))).card=
      (old B₀).card := by
  have hh : 0<36*k := by obtain ⟨k,hk⟩ := hk;omega
  have hev : Even (36*k) := (by decide : Even 36).mul_right _
  rw [rim_eq hw hh hev hb,ends hw hk]
  have hr : group (w^3) labels⊆Directions.roots (36*k) :=
    group_sub (triple hw) hh (dvd_mul_of_dvd_left (by decide) _)
  have he : ((Directions.roots (36*k)\group w (paired B₀))∩group (w^3) labels) =
      group (w^3) (old B₀) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h₂
      apply mem_image_of_mem
      refine mem_filter.mpr ⟨hi,fun hp => (mem_sdiff.mp h₁).2 ?_⟩
      rw [←pow_mul]
      exact mem_image_of_mem _ hp
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have hi' : (w^3)^i∈group (w^3) labels := mem_image_of_mem _ hi
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hr hi',?_⟩,hi'⟩
    rw [←pow_mul,group_mem hw (B₀:=paired B₀) (fun _ h => hb _ (mem_filter.mp h).1)
      (show 3*i<36 by have := (label_data _ hi).1;omega)]
    exact hp
  rw [he,group_card (B₀:=old B₀) (triple hw) (fun _ hi => (label_data _ (mem_filter.mp hi).1).1)]

end Quarter

end External

end Directions.BandGap.Lift.Drop.Gram.Window
