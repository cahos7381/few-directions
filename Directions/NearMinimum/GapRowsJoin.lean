module

public import Directions.NearMinimum.GapRowsOrdinary

/-!
# Joining a short orbit to whole rotation classes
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

variable {w : ℂ}

theorem widen {a : Tri} (ha : a.Proper P) (hs : P ⊆ X) : a.Proper X :=
  ⟨hs ha.1,hs ha.2.1,hs ha.2.2.1,ha.2.2.2⟩

theorem batch (hh : 0<h) (hs : P ⊆ poly h) (hx : X ⊆ poly h)
    (hw : ∀ t ∈ U, ∀ x ∈ X, (shapeRow t w x).Proper P) :
    let F := (U ×ˢ X).image (row w)
    F.card=U.card*X.card ∧ (∀ a ∈ F, a.Proper P) ∧
      (charted P F).card ≤ U.card*h := by
  have hi : Set.InjOn (row w) ↑(U ×ˢ X) :=
    fun _ he _ _ e => row_inj (unit_ne (roots_unit hh (hx (mem_product.mp he).2))) e
  refine ⟨by rw [card_image_of_injOn hi,card_product],?_,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact hw _ (mem_product.mp he).1 _ (mem_product.mp he).2
  rw [←OrbitTable.palette_count hh U w]
  apply card_le_card
  intro b hb
  obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hb
  obtain ⟨⟨u,x⟩,he,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,hx'⟩ := mem_product.mp he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_image.mpr ⟨(u,x*p),mem_product.mpr ⟨hu,mul_mem_roots hh (hx hx') (hs hp)⟩,
    (read_product hh (widen (hw _ hu _ hx') hs) (hs hp) hn (u:=u) (v:=w) rfl rfl).symm⟩

theorem join (hh : 0<h) (hs : P ⊆ poly h) (hx : X ⊆ poly h)
    (hw : ∀ t ∈ U, ∀ x ∈ X, (shapeRow t w x).Proper P)
    (hne : w ≠ v) (ha : ∀ a ∈ A, (shapeRow u v a).Proper P) :
    ∃ I T, Config P I T ∧ I.card=U.card*X.card+A.card ∧
      (data P I T).card ≤ U.card*h + (charted P (orbit u v A)).card := by
  let F := (U ×ˢ X).image (row w)
  let B := orbit u v A
  obtain ⟨hf,hf',hf''⟩ := batch hh hs hx hw
  have hd : Disjoint F B := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨⟨t,x⟩,he,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he'⟩ := mem_image.mp hb
    have ha : y=x := congrArg Tri.a he'
    have hv : v*y=w*x := congrArg Tri.c he'
    rw [ha] at hv
    exact hne (mul_right_cancel₀ (unit_ne (roots_unit hh (hx (mem_product.mp he).2))) hv.symm)
  have hg : Standard (fun z => ‖z‖=1) := Or.inl rfl
  have ht : ∀ a ∈ F ∪ B, a.Proper P := by
    intro a h
    rcases mem_union.mp h with h|h
    · exact hf' _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ha _ hx
  obtain ⟨I,T,cfg,hi,hc⟩ := indexed (hg.general (fun _ h => roots_unit hh (hs h))) ht
  refine ⟨I,T,cfg,?_,?_⟩
  · rw [hi,card_union_of_disjoint hd,hf,orbit_size]
  rw [size,hc,charted,union_biUnion]
  exact (card_union_le _ _).trans (Nat.add_le_add_right hf'' _)

end Library

end CompleteViews

end Directions
