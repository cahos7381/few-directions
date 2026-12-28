module

public import Directions.NearMinimum.LowRowsUpper

/-!
# Turning a palette of allowed products into an example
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

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

theorem list_example (hh : 0<h) (hs : P⊆poly h) (ha : ∀ a∈A, (shapeRow u v a).Proper P)
    (hp : P.card=n) (hr : A.card=r) (hc : (charted P (orbit u v A)).card≤k) :
    r∈feasibleRows n k := by
  have hg : Standard (fun z => ‖z‖=1) := Or.inl rfl
  have ht (b) (hb : b∈orbit u v A) : b.Proper P := by
    obtain ⟨a,hx,rfl⟩ := mem_image.mp hb
    exact ha _ hx
  obtain ⟨I,T,cfg,hi,he⟩ := indexed (hg.general (fun _ h => roots_unit hh (hs h))) ht
  refine ⟨P,I,T,hp,cfg,hi.trans ((orbit_size ..).trans hr),?_⟩
  change (data P I T).card ≤ k
  rwa [size,he]

theorem product_example (hh : 0<h) (hs : P⊆poly h) (ha : ∀ a∈A, (shapeRow u v a).Proper P)
    (hp : P.card=n) (hr : A.card=r)
    (hc : ∀ a∈A, ∀ p∈P, p∉(shapeRow u v a).pts → a*p∈W) (hw : W.card≤k) :
    r∈feasibleRows n k := by
  apply list_example hh hs ha hp hr
  have ht : charted P (orbit u v A) ⊆ W.image (bundle u v) := by
    intro w h
    obtain ⟨a,ha',he⟩ := mem_biUnion.mp h
    obtain ⟨a,hm,rfl⟩ := mem_image.mp ha'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact mem_image.mpr ⟨a*p,hc a hm p hp hn,
      (read_product hh (widen (ha _ hm) hs) (hs hp) hn (u:=u) (v:=v) rfl rfl).symm⟩
  exact (card_le_card ht).trans (card_image_le.trans hw)

theorem empty_example (hn : 0<n) (k : ℕ) : 0∈feasibleRows n k := by
  apply list_example hn (Subset.refl (poly n)) (A:=∅) (u:=1) (v:=1) (by simp) (card_roots hn) rfl
  simp [charted,orbit]

end Library

end CompleteViews

end Directions
