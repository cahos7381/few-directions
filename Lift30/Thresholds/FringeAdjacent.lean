/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FringeCyclic

/-!
# Which four vertices of a hexagon give five restricted products
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem six_table : ∀ i : Fin 6, i≠0 →
    ((offDiagonal (univ \ {0,i})).card=5 ↔ i=1 ∨ i=5) := by
  decide

def AdjacentGap (A : Finset ℂ) (a : ℂ) : Prop :=
  ∃ x∈Directions.layer 6 a, ∃ w, IsPrimitiveRoot w 6 ∧ A=Directions.layer 6 a \ {x,x*w}

theorem six_count (ha : ‖a‖=1) (hx : x∈Directions.layer 6 a) (hw : IsPrimitiveRoot w 6)
    (i : Fin 6) :
    (products (Directions.layer 6 a \ {x,circleIndex x w i})).card=
      (offDiagonal (univ \ {0,i})).card := by
  have hh : 0<6 := by decide
  have ht := circle_card hh ha hx hw (univ \ {0,i})
  rw [image_sdiff _ _ (circle_injective (unit_ne (layer_unit hh ha hx)) hw),
    circle_all hh (unit_ne ha) hx hw,image_insert,image_singleton,
    show circleIndex x w (0:Fin 6)=x by simp [circleIndex]] at ht
  exact ht

theorem adjacent_iff (ha : ‖a‖=1) (hs : A⊆Directions.layer 6 a) (hn : A.card=4) :
    (products A).card=5 ↔ AdjacentGap A a := by
  have hh : 0<6 := by decide
  constructor
  · intro hm
    have hl : (Directions.layer 6 a \ A).card=2 := by
      rw [card_sdiff_of_subset hs,card_layer hh (unit_ne ha),hn]
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hl
    have hx : x∈Directions.layer 6 a :=
      (mem_sdiff.mp (show x∈Directions.layer 6 a \ A by rw [he];simp)).1
    have hy : y∈Directions.layer 6 a :=
      (mem_sdiff.mp (show y∈Directions.layer 6 a \ A by rw [he];simp)).1
    have hc : A=Directions.layer 6 a \ {x,y} := by
      rw [←he,Finset.sdiff_sdiff_eq_self hs]
    let w := Complex.exp (2*Real.pi*Complex.I/6)
    have hw : IsPrimitiveRoot w 6 := by
      simpa using Complex.isPrimitiveRoot_exp 6 (by decide)
    have hy' := hy
    rw [←circle_all hh (unit_ne ha) hx hw] at hy'
    obtain ⟨i,_,hi⟩ := mem_image.mp hy'
    have hi' : i≠0 := by rintro rfl;exact hxy (by simpa [circleIndex] using hi)
    rw [hc,←hi,six_count ha hx hw] at hm
    rcases (six_table i hi').mp hm with rfl|rfl
    · exact ⟨x,hx,w,hw,by simpa [circleIndex,←hi] using hc⟩
    have hv : y*w=x := by
      rw [←hi,circleIndex,mul_assoc,←pow_succ,show (5:Fin 6).val+1=6 from rfl,
        hw.pow_eq_one,mul_one]
    exact ⟨y,hy,w,hw,by rw [hv,pair_comm,hc]⟩
  rintro ⟨x,hx,w,hw,rfl⟩
  have ht := six_count ha hx hw 1
  rw [show circleIndex x w (1:Fin 6)=x*w by simp [circleIndex]] at ht
  rw [ht]
  exact (six_table 1 (by decide)).mpr (.inl rfl)

end Directions.BandGap.Lift.Drop.Gram.Three
