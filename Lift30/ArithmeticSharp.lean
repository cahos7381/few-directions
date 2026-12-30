/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticTwinSharp
public import Lift30.ArithmeticUniversalVerified

/-!
# The sharp deletion envelope and the inverse theorem over arbitrary real fields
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

/-- Maximum number of missing vertices for a deficit between zero and four. -/
def maximum (s : ℕ) (double : Bool) : ℕ :=
  if double then 8-s-s%2 else if s≤2 then 9-s else 7-s

theorem attaining (hs : s≤4) (d : Bool) (N : ℕ) :
    ∃ h≥N, Attains h s (maximum s d) d := by
  cases d
  · by_cases he : s≤2
    · exact ⟨30*(N+1),by omega,by
        simpa only [maximum,Bool.false_eq_true,ite_false,he,ite_true] using
          attain_seven (h:=30*(N+1)) (by omega) (dvd_mul_right ..) he⟩
    exact ⟨24*(N+1),by omega,by
      simpa only [maximum,Bool.false_eq_true,ite_false,he] using
        Quarter.attain_five (h:=24*(N+1)) (by omega) (dvd_mul_right ..) (s:=s) (by omega) hs⟩
  exact ⟨36*(2*N+1),by omega,Quarter.attain (show Odd (2*N+1) from ⟨N,rfl⟩) hs⟩

theorem sharp (hs : s≤4) (d : Bool) (N : ℕ) :
    IsGreatest {r | ∃ h≥N, Attains h s r d} (maximum s d) := by
  refine ⟨attaining hs d N,?_⟩
  rintro r ⟨h,-,A,p,o,rfl,he⟩
  cases d
  · have := o.solo_caps he
    simp only [maximum,Bool.false_eq_true,ite_false]
    split_ifs at * <;> omega
  have := o.twin_caps he
  simp only [maximum,ite_true]
  omega

def SharpPole (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ h A p d, P=cloud A p d ∧ Shape h A p d ∧ Charted K h p ∧ Balance h A p d s ∧ Caps h A p d s

theorem sharpen : Pole K P s ↔ SharpPole K P s := by
  constructor
  · rintro ⟨h,A,p,d,rfl,o,hc,hb⟩
    exact ⟨_,_,_,_,rfl,o,hc,hb,o.caps hb⟩
  rintro ⟨h,A,p,d,rfl,o,hc,hb,-⟩
  exact ⟨_,_,_,_,rfl,o,hc,hb⟩

end External

open Compression

def SharpCatalogue (K : IntermediateField ℚ ℝ) (C : ℕ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ F : PlaneMap, Polygon K C (P.image F) s ∨
    (s=0 ∧ RealParts K (P.image F) ∧ ∃ h, Triple (P.image F) h) ∨
      Progression K (P.image F) s ∨ External.SharpPole K (P.image F) s

theorem sharp_verified :
    ∃ C N : ℕ, 1≤C ∧ ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ) s, N≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ SharpCatalogue K C P s) := by
  obtain ⟨C,N,hC,hN⟩ := universal_verified
  refine ⟨C,N,hC,?_⟩
  intro K P s hn
  rw [hN K P s hn]
  simp only [SharpCatalogue,Catalogue,Normal,External.sharpen]

end Directions.BandGap.Lift.Drop.Gram.Window
