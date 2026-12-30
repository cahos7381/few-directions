/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticSeparate

/-!
# When the non-diametral contacts repeat an antipode or a tangent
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

def exceptional (h : ℕ) (p : ℂ) : Prop :=
  (∃ x ∈ hits h p, -x ∈ hits h p) ∨
    (∃ x ∈ hits h p, ∃ y ∈ hits h p, x ≠ y ∧ partner p x=x ∧ partner p y=y)

theorem through_opposite (ha : Through p x y) (hb : Through p (-x) (-y)) : y= -x := by
  unfold Through at *
  linear_combination (hb-ha)/2

theorem antipodal_odd (hm : Odd m) (hh : 0<2*m) (ho : ‖p‖≠1)
    (hx : x ∈ hits (2*m) p) (hx' : -x ∈ hits (2*m) p) :
    (hits (2*m) p).card ≤ 4 := by
  have ha := hit_chord hh ho hx
  have hb := hit_chord hh ho hx'
  have hn : partner p x ≠ partner p (-x) := by
    intro h
    have he := (Fu.swap_hit hh ho hx).2.symm.trans
      ((congrArg (partner p) h).trans (Fu.swap_hit hh ho hx').2)
    exact unit_ne (roots_unit hh (mem_hits.mp hx).1) (neg_eq_self.mp he.symm)
  have ht : partner p x ≠ -partner p (-x) := by
    intro e
    rw [show partner p (-x) = -partner p x by rw [e,neg_neg]] at hb
    exact (mem_hits.mp hx).2.2 (through_opposite ha hb)
  have hs : hits (2*m) p ⊆ {x,-x,partner p x,partner p (-x)} := by
    intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_hits.mp hv
    have he := Reduction.opposite hm hh ha hb (hit_chord hh ho hv)
      (mem_hits.mp hx).1 (mem_hits.mp hx).2.1 (mem_hits.mp hx').2.1 h₁ h₂ hn ht
    simp only [mem_insert,mem_singleton]
    have hw := (Fu.swap_hit hh ho hv).2.symm
    rcases he with (h|h)|(h|h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hw.trans (congrArg (partner p) h))))
    · exact .inr (.inr (.inr (hw.trans (congrArg (partner p) h))))
  refine (card_le_card hs).trans ?_
  have h₁ := card_insert_le x {-x,partner p x,partner p (-x)}
  have h₂ := card_insert_le (-x) {partner p x,partner p (-x)}
  have h₃ := card_insert_le (partner p x) {partner p (-x)}
  rw [card_singleton] at h₃
  omega

theorem tangents_odd (hm : Odd m) (hh : 0<2*m) (ho : ‖p‖≠1)
    (hx : x ∈ hits (2*m) p) (hy : y ∈ hits (2*m) p) (hxy : x ≠ y)
    (hu : partner p x=x) (hv : partner p y=y) :
    (hits (2*m) p).card ≤ 2 := by
  have ha := hit_chord hh ho hx
  have hb := hit_chord hh ho hy
  rw [hu] at ha
  rw [hv] at hb
  have hn : x ≠ -y := by
    intro e
    rw [e] at ha
    exact unit_ne (roots_unit hh (mem_hits.mp hy).1) (neg_eq_self.mp (through_opposite hb ha).symm)
  have hs : hits (2*m) p ⊆ (hits (2*m) p).filter fun v => partner p v=v := by
    intro v hw
    obtain ⟨h₁,h₂,h₃⟩ := mem_hits.mp hw
    have he := Reduction.tangencies hm hh ha hb (hit_chord hh ho hw)
      (mem_hits.mp hx).1 (mem_hits.mp hy).1 h₁ h₂ hxy hn
    exact mem_filter.mpr ⟨hw,(he.resolve_right (fun e => h₃ (neg_eq_iff_eq_neg.mp e.symm))).symm⟩
  exact (card_le_card hs).trans
    (tangent_bound ho (fun _ h => roots_unit hh (mem_hits.mp h).1))

theorem exceptional_odd (hm : Odd m) (hh : 0<2*m) (ho : ‖p‖≠1)
    (ha : exceptional (2*m) p) : Fu.weight p (hits (2*m) p) ≤ 6 := by
  have := tangent_bound ho (T:=hits (2*m) p) (fun _ h => roots_unit hh (mem_hits.mp h).1)
  unfold Fu.weight
  rcases ha with ⟨x,hx,hx'⟩|⟨x,hx,y,hy,hn,hu,hv⟩
  · have := antipodal_odd hm hh ho hx hx'
    omega
  have := tangents_odd hm hh ho hx hy hn hu hv
  omega

end External

end Directions.BandGap.Lift.Drop.Gram.Window
