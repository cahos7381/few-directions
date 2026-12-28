module

public import Directions.Conic.WireRuler

/-!
# A directed edge of a given color determines its conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}
variable {Q R : ℕ → ℂ} {L J : ℂ → ℝ} {θ : Shade} {side : Bool}

abbrev Paint := Shade × Bool

structure Stamp (P X : Finset ℂ) (x y : ℂ) (θ : Shade) (side : Bool)
    (Q : ℕ → ℂ) (L : ℂ → ℝ) (α β : ℝ) : Prop where
  full : Full P X
  distinct : Distinct X Q 193
  first : Q 96=x
  last : Q 97=y
  beam : Measures x y β L
  ray : RaySide side β
  climb : Climbs (L ∘ Q)
  fill : ∀ z∈P, L (Q 0)≤L z → L z≤L (Q 193) → z∈X
  grade : Graded (rightSeq (L ∘ Q)) (leftSeq (L ∘ Q))
    (rightSeq (horizontal x y ∘ Q)) (leftSeq (horizontal x y ∘ Q)) α θ

def Mark (P X : Finset ℂ) (x y : ℂ) (t : Paint) :=
  ∃ Q L α β, Stamp P X x y t.1 t.2 Q L α β

variable {a₀ a₁ b₀' b₁ : ℝ}

theorem Stamp.identify
    (ha : Stamp P X x y θ side Q L a₀ a₁) (hb : Stamp P Y x y θ side R J b₀' b₁)
    (hg : General P) (hf : Fits (rightSeq (J ∘ Q)) (rightSeq (J ∘ R)) ∨
      Fits (leftSeq (J ∘ Q)) (leftSeq (J ∘ R))) : X=Y := by
  have h₀ : (J ∘ Q) 96=(J ∘ R) 96 := congrArg J (ha.first.trans hb.first.symm)
  have h₁ : (J ∘ Q) 97=(J ∘ R) 97 := congrArg J (ha.last.trans hb.last.symm)
  have hh : ∃ s : ℕ, s+4≤193 ∧ ∀ i≤4, J (R 0)≤J (Q (s+i)) ∧ J (Q (s+i))≤J (R 193) := by
    rcases hf with h|h
    · exact ⟨96,by decide,fun _ hi => h.right h₀ h₁ hb.climb hi⟩
    exact ⟨93,by decide,fun _ hi => h.left h₀ h₁ hb.climb hi⟩
  obtain ⟨s,hs,h⟩ := hh
  have hd : Distinct (X∩Y) (win Q s) 4 := by
    refine ⟨fun i hi => ?_,(ha.distinct.shift hs).sep⟩
    have hm := (ha.distinct.shift hs).mem i hi
    exact mem_inter.mpr ⟨hm,hb.fill _ (ha.full.sub hm) (h i hi).1 (h i hi).2⟩
  exact ha.full.same hg hb.full hd.size

theorem Stamp.ordered
    (ha : Stamp P X x y θ side Q L a₀ a₁) (hb : Stamp P Y x y θ side R J b₀' b₁)
    (hP : Regular P) (hu : 0<δ) (hv : δ≤1) (he : b₁=δ*a₁) : X=Y := by
  have hd : y.re≠x.re := by
    rw [←ha.first,←ha.last]
    exact hP.re_ne (ha.full.sub (ha.distinct.mem 97 (by decide)))
      (ha.full.sub (ha.distinct.mem 96 (by decide))) (ha.distinct.ne (by decide) (by decide))
  have hh := ha.grade.alternative hb.grade hu hv (ha.beam.right hb.beam hd he R)
  rw [←ha.beam.right hb.beam hd he Q,←ha.beam.left hb.beam hd he Q] at hh
  rcases hh with h|h|h
  · exact ha.identify hb hP.gen (.inl h)
  · exact ha.identify hb hP.gen (.inr h)
  exact (hb.identify ha hP.gen (.inl h)).symm

theorem Mark.unique {t : Paint} (hP : Regular P) (ha : Mark P X x y t)
    (hb : Mark P Y x y t) : X=Y := by
  obtain ⟨Q,L,α,β,ha⟩ := ha
  obtain ⟨R,J,γ,δ,hb⟩ := hb
  rcases ha.ray.order hb.ray with ⟨u,hu,hv,he⟩|⟨u,hu,hv,he⟩
  · exact ha.ordered hb hP hu hv he
  exact (hb.ordered ha hP hu hv he).symm

end Wiring

end Directions
