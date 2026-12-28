module

public import Directions.NearMinimum.CompleteObsExceptions

/-!
# A rational row-density bound with arbitrary fixed slack
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def threshold (d D s : ℕ) :=
  max (max (max 5 (linearLimit (2*d) 2 D)) (max (2*s) (5*ratio d D)))
    (max (extremes (ratio d D) D) (margin (ratio d D) d D s))

def cost (d k D : ℕ) := max 1 (2*bins d k D)

namespace Config
variable (cfg : Config P I T)
include cfg

theorem normal (hD : 0<D) (hk : 0<k) (hd : 0<d) (hr : k*P.card ≤ d*I.card+s)
    (hc : (data P I T).card ≤ D*P.card) (hn : threshold d D s < P.card) :
    ∃ (F : PlaneMap) (X : Finset ℂ),
      Stage (P.image F) X I (transform F T) D (ratio d D) ∧
      (outside (P.image F) X).card ≤ bins d k D := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  obtain ⟨h₁,h₃⟩ := max_lt_iff.mp h₁
  obtain ⟨hs,hv⟩ := max_lt_iff.mp h₃
  obtain ⟨he,hm⟩ := max_lt_iff.mp h₂
  have hl := Nat.le_mul_of_pos_left P.card hk
  have hj : P.card ≤ 2*d*I.card := by linarith only [hl,hr,hs]
  rw [size] at hc
  obtain ⟨F,X,ha⟩ := cfg.stage hd hj hc h₁ hv.le
  refine ⟨F,X,ha,ha.orbits (s:=s) hD hk ?_ ?_ ?_ ?_⟩
  · exact (show d ≤ 256*d by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos hD 2))
  · rwa [card_image_of_injective _ F.injective]
  · rw [card_image_of_injective _ F.injective]; exact he.le
  rwa [card_image_of_injective _ F.injective]

theorem inverse (hD : 0<D) (hk : 0<k) (hd : 0<d) (hr : k*P.card ≤ d*I.card+s)
    (hc : (data P I T).card ≤ D*P.card) (hn : threshold d D s < P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card + cost d k D ∧
      ∀ Y ⊆ P, OnConic Y → cost d k D+4 < Y.card → Y ⊆ X := by
  obtain ⟨F,A,ha,ho⟩ := cfg.normal hD hk hd hr hc hn
  obtain ⟨f,hf,hx,_⟩ := ha.standard
  have hu := (orbit_size ha.cfg.gen ha.sub ho).1
  rw [card_image_of_injective _ F.injective] at hu
  have hs : A.image F.symm ⊆ P :=
    (image_mono _ ha.sub).trans (by rw [image_affine_symm])
  obtain ⟨X,hX,hi⟩ := Observers.extend hs ((hf.conic hx).image_affine _)
  have ht : P.card ≤ X.card + cost d k D := by
    have hh := card_le_card hi
    rw [card_image_of_injective _ F.symm.injective] at hh
    exact hu.trans (Nat.add_le_add_right hh _)
  refine ⟨X,hX.sub,hX.conic,ht,?_⟩
  intro Y hy he hl
  obtain ⟨Z,hz,hz'⟩ := Observers.extend hy he
  suffices X=Z by rwa [this]
  apply hX.same cfg.gen hz
  have h₁ := card_union_add_card_inter X Z
  have h₂ := card_le_card (union_subset hX.sub hz.sub)
  have h₃ := card_le_card hz'
  omega

end Config

end CompleteViews

end Directions
