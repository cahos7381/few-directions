/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticAxes

/-!
# The exact arithmetic test for the exceptional pole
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

def Charted (K : IntermediateField ℚ ℝ) (h : ℕ) (p : ℂ) : Prop :=
  ∃ u : ℝ, u≠0 ∧ u^2∈K ∧ Axes K u p ∧ ∀ x∈Directions.roots h, Axes K u x

namespace Shape
variable (o : Shape h A p d₀)
include o

theorem field (hn : 5≤A.card) :
    Over K (cloud A p d₀) ↔ Charted K h p := by
  constructor
  · intro hp
    have hs : insert p A⊆cloud A p d₀ := by
      unfold cloud
      split
      · exact subset_insert ..
      exact Subset.rfl
    obtain ⟨hp',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨u,h₁⟩ := (real_parts o.unit (hp.mono hs') hn).system o.unit (by omega)
    have ha : ∀ x∈Directions.roots h, Axes K u x := by
      intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_div.mp (dense_ratio o.pos o.regular hx)
      exact h₁.ratio _ hy _ hz
    exact ⟨u,h₁.nonzero,h₁.square,extend o.general hp hs' (by omega)
      (fun _ hx => ha _ (o.sub hx)) _ hp',ha⟩
  rintro ⟨u,hu,_,hp,ha⟩
  apply axes_frame one_ne_zero hu
  intro x hx
  rw [div_one]
  unfold cloud at hx
  split at hx
  · rcases mem_insert.mp hx with rfl|hx
    · exact axes_neg hp
    rcases mem_insert.mp hx with rfl|hx
    · exact hp
    exact ha _ (o.sub hx)
  rcases mem_insert.mp hx with rfl|hx
  · exact hp
  exact ha _ (o.sub hx)

end Shape

def Pole (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ h A p d, P=cloud A p d ∧ Shape h A p d ∧ Charted K h p ∧ Balance h A p d s

theorem pole_of (hg : General P) (hp : Over K P) (hn : 64≤P.card)
    (hm : (codes P).card+s=2*P.card) (ho : Outlying P p h) : Pole K P s := by
  obtain ⟨d,he,o,hh⟩ := reduce hg hn hm ho
  exact ⟨_,_,_,_,he,o,(o.field (by have := ho.size_zero;omega)).mp (by rwa [←he]),hh⟩

theorem Pole.result (h : Pole K P s) (hn : 7≤P.card) :
    General P ∧ Over K P ∧ (codes P).card+s=2*P.card := by
  obtain ⟨h,A,p,d,rfl,o,hc,hb⟩ := h
  have := o.card
  exact ⟨o.general,(o.field (by split_ifs at this <;> omega)).mpr hc,o.balance.mpr hb⟩

end External

end Directions.BandGap.Lift.Drop.Gram.Window
