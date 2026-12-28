module

public import Directions.NearMinimum.RidgeRowsCyclic

/-!
# The normalized set and its row descriptions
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

variable {G : Type*} [CommGroup G] {α β γ δ : G}

theorem shape_polygon (he : P=Directions.roots P.card) (hp : 0<P.card)
    (hm : modelRows P I T l D) : modelRows P I T P.card D := by
  obtain ⟨hu,hr,M,hM,hc,hf⟩ := hm
  refine ⟨hu,?_,M,hM,hc,?_⟩
  · intro u hu x hx
    apply he.symm.subset
    exact mul_mem_roots hp hu (he.subset hx)
  intro i hi
  obtain ⟨j,hj,u,hu,ht⟩ := hf i hi
  have h₁ := hr _ hu _ (he.symm.subset (one_mem_roots hp))
  rw [mul_one] at h₁
  exact ⟨j,hj,u,he.subset h₁,ht⟩

namespace Config
variable (cfg : Config P I T)
include cfg

theorem polygon (hs : Board.Ample P I D) (hc : (colors P I T).card ≤ D*P.card)
    (hu : ∀ x ∈ P, ‖x‖=1) (hd : D*P.card < 2*I.card) :
    ∃ F : PlaneMap, P.image F = Directions.roots P.card ∧
      modelRows (P.image F) I (transform F T) P.card D := by
  obtain ⟨F,hF⟩ := Board.entire hu cfg hs hc hd
  have he : P.image F.symm=Directions.roots P.card := by
    exact (congrArg (fun S : Finset ℂ => S.image F.symm) hF).trans (image_affine_symm ..)
  have hh := card_image_of_injective P F.symm.injective
  have h₁ : Board.Ample (P.image F.symm) I D := by rwa [Board.Ample,hh]
  have h₂ : ∀ x ∈ P.image F.symm, ‖x‖=1 := by
    rw [he]
    have := hs.1
    exact fun _ hx => roots_unit (by omega) hx
  obtain ⟨l,_,_,hm⟩ := Board.cyclic (cfg.move F.symm) h₁ (by rwa [color_move,hh]) h₂
  have h₃ := hs.1
  have hf := shape_polygon (P:=P.image F.symm) (by rwa [hh]) (by omega) hm
  rw [hh] at hf
  exact ⟨F.symm,he,hf⟩

theorem classified (hD : 0<D) (hd : 0<d) (ha : P.card ≤ d*I.card)
    (hs : Board.Ample P I D) (hc : (data P I T).card ≤ D*P.card)
    (hn : closureBound d D < P.card) :
    (data P I T).card = D*P.card ∧
    (∃ (F : PlaneMap) (l : ℕ), l ≤ P.card ∧ I.card ≤ D*l ∧
      modelRows (P.image F) I (transform F T) l D) ∧
    (D*P.card < 2*I.card → ∃ F : PlaneMap, P.image F = Directions.roots P.card ∧
      modelRows (P.image F) I (transform F T) P.card D) := by
  obtain ⟨F,a₀⟩ := cfg.whole hD hd ha ((Nat.le_add_right _ _).trans hs.2) hc hn
  have hh := card_image_of_injective P F.injective
  have hs' : Board.Ample (P.image F) I D := by rwa [Board.Ample,hh]
  have hu := a₀.circle hs'
  have he := Board.saturation a₀.cfg (Duo.circle hu) square_bound_units hs' a₀.colors_le
  rw [color_move,hh] at he
  rw [size]
  obtain ⟨l,hl,hi,hm⟩ := Board.cyclic a₀.cfg hs' a₀.colors_le hu
  refine ⟨he,⟨F,l,hl.trans_eq hh,hi,hm⟩,?_⟩
  intro hw
  obtain ⟨B,hb,ht⟩ := a₀.cfg.polygon hs' a₀.colors_le hu (by rwa [hh])
  rw [hh] at hb ht
  refine ⟨F.trans B,?_,?_⟩
  · rw [image_image] at hb
    exact hb
  rw [image_image] at ht
  exact ht

end Config

end CompleteViews

end Directions
