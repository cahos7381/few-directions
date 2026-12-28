module

public import Directions.NearMinimum.ExtraRowsCap

/-!
# Pulling the improved density bound back from the standard conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}
namespace Config
variable (cfg : Config P I T)
include cfg

theorem dense (hD : 0<D) (hk : 0<k) (hd : 0<d) (hr : k*P.card ≤ d*I.card)
    (hc : (data P I T).card ≤ D*P.card) (hn : capLimit d k D < P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card + cap d k D ∧
      ∀ Y ⊆ P, OnConic Y → cap d k D+4 < Y.card → Y ⊆ X := by
  obtain ⟨hn,hm⟩ := max_lt_iff.mp hn
  obtain ⟨F,A,ha,_⟩ := cfg.normal hD hk hd (s:=0) hr hc hn
  obtain ⟨f,hf,hx,_⟩ := ha.standard
  have hu := ha.cap_bound (k:=k) (d:=d)
    (by rwa [card_image_of_injective _ F.injective]) hD hd hk
    (by rwa [card_image_of_injective _ F.injective])
  rw [card_image_of_injective _ F.injective] at hu
  have hs : A.image F.symm ⊆ P :=
    (image_mono _ ha.sub).trans (by rw [image_affine_symm])
  obtain ⟨X,hX,hi⟩ := Observers.extend hs ((hf.conic hx).image_affine _)
  have ht : P.card ≤ X.card + cap d k D := by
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
