/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticSoloSharp

/-!
# The right-angle equality model in a dodecagon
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

def pole (w : ℂ) := 1+w^3

def labels : Finset ℕ := {0,1,2,3,5,10}

def mate (k : ℕ) :=
  if k=1 then 10 else if k=2 then 5 else if k=5 then 2 else if k=10 then 1 else k

def group (w : ℂ) (B : Finset ℕ) := B.image (w^·)

theorem group_injective (hw : IsPrimitiveRoot w n) (hb : ∀ i∈B₀, i<n) :
    Set.InjOn (w^·) (B₀:Set ℕ) := fun _ hi _ hj he => hw.pow_inj (hb _ hi) (hb _ hj) he

theorem group_card (hw : IsPrimitiveRoot w n) (hb : ∀ i∈B₀, i<n) :
    (group w B₀).card=B₀.card := card_image_of_injOn (group_injective hw hb)

theorem group_mem (hw : IsPrimitiveRoot w n) (hb : ∀ i∈B₀, i<n) (hl : k<n) :
    w^k∈group w B₀ ↔ k∈B₀ := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  exact hw.pow_inj (hb _ hj) hl he ▸ hj

theorem group_sub (hw : IsPrimitiveRoot w n) (hh : 0<h) (hd : n∣h) :
    group w B₀ ⊆ Directions.roots h := by
  apply image_subset_iff.mpr
  intro i _
  rw [mem_roots hh,←pow_mul,mul_comm i,pow_mul,(hw.pow_eq_one_iff_dvd _).mpr hd,one_pow]

theorem half (hw : IsPrimitiveRoot w 12) : w^6= -1 := by
  have h : (w^6)^2=1 := by rw [←pow_mul];exact hw.pow_eq_one
  exact (sq_eq_one_iff.mp h).resolve_left (hw.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem quarter (hw : IsPrimitiveRoot w 12) : (w^3)^2= -1 := by rw [←pow_mul];exact half hw

theorem pole_conj (hw : IsPrimitiveRoot w 12) : conj (pole w)=1-w^3 := by
  have hu : ‖w^3‖=1 := by rw [norm_pow,hw.norm'_eq_one (by decide),one_pow]
  unfold pole
  rw [map_add,map_one,sub_eq_add_neg]
  congr 1
  apply mul_left_cancel₀ (unit_ne hu)
  rw [unit_conj hu,mul_neg,←sq,quarter hw,neg_neg]

theorem nonzero (hw : IsPrimitiveRoot w 12) : pole w≠0 := by
  intro h
  have he : w^3= -1 := by unfold pole at h;linear_combination h
  have := quarter hw
  rw [he] at this
  norm_num at this

theorem off (hw : IsPrimitiveRoot w 12) : ‖pole w‖≠1 := by
  intro h
  have he := unit_conj h
  rw [pole_conj hw,pole] at he
  have h' := quarter hw
  have : (1:ℂ)=0 := by linear_combination he+h'
  exact one_ne_zero this

theorem axis (hw : IsPrimitiveRoot w 12) : code (pole w)=w^3 := by
  rw [code,div_eq_iff (by simpa using nonzero hw),pole_conj hw,pole]
  linear_combination quarter hw

theorem lines (hw : IsPrimitiveRoot w 12) :
    Through (pole w) 1 1 ∧ Through (pole w) (w^3) (w^3) ∧
    Through (pole w) (w^2) (w^5) ∧ Through (pole w) (w^10) w := by
  have h₁ : Touch (pole w) 1 := by rw [Touch,pole_conj hw,pole];ring
  have h₂ : Touch (pole w) (w^3) := by
    rw [Touch,pole_conj hw,pole]
    linear_combination (1-w^3)*quarter hw
  have hn : 1≠w^3 := (hw.pow_ne_one_of_pos_of_lt (by decide) (by decide)).symm
  have he : (w^2)^2-w^2+1=0 := by
    have hh : w^2+1≠0 := by
      intro h
      apply hw.pow_ne_one_of_pos_of_lt (by decide : 4≠0) (by decide)
      rw [show 4=2*2 by decide,pow_mul,eq_neg_of_add_eq_zero_left h]
      norm_num
    apply mul_left_cancel₀ hh
    linear_combination half hw
  have he' : (w^10)^2-w^10+1=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 (hw.ne_zero (by decide)))
    linear_combination he+(w^12-w^2+1)*hw.pow_eq_one
  exact ⟨h₁,h₂,by rw [show w^5=w^3*w^2 from pow_add w 3 2]
                  exact (Twin.quarter_secant (quarter hw) h₁ h₂ hn).mpr he,
    by
      have h := (Twin.quarter_secant (quarter hw) h₁ h₂ hn).mpr he'
      rwa [←pow_add,show 3+10=12+1 by decide,pow_add,hw.pow_eq_one,one_mul,pow_one] at h⟩

theorem incident (hw : IsPrimitiveRoot w 12) (hk : k∈labels) :
    Through (pole w) (w^k) (w^(mate k)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := lines hw
  have ha : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=5 ∨ k=10 := by simpa [labels] using hk
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [mate]
  · exact h₁
  · exact h₄.swap
  · exact h₃
  · exact h₂
  · exact h₃.swap
  · exact h₄

theorem partner_eq (hw : IsPrimitiveRoot w 12) (hk : k∈labels) :
    partner (pole w) (w^k)=w^(mate k) :=
  (incident hw hk).partner_eq (by rw [norm_pow,hw.norm'_eq_one (by decide),one_pow]) (off hw)

end Quarter

end External

end Directions.BandGap.Lift.Drop.Gram.Window
