module

public import Directions.NearMinimum.RidgeRowsCircle

/-!
# A geometric description of all near-capacity rows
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

def rotateTri (u : ℂ) (a : Tri) : Tri := ⟨u*a.a,u*a.b,u*a.c⟩

def modelRows (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (l D : ℕ) : Prop :=
  (∀ x ∈ P, ‖x‖=1) ∧
  (∀ u ∈ Directions.roots l, ∀ x ∈ P, u*x ∈ P) ∧
  ∃ M ⊆ I, M.card ≤ D ∧
    ∀ i ∈ I, ∃ j ∈ M, ∃ u ∈ Directions.roots l, T i=rotateTri u (T j)

def fullInk (a : Tri) (p : ℂ) : Color := (-(a.a*p),-(a.b*p),-(a.c*p))

theorem recover_ink (hu : ∀ x ∈ P, ‖x‖=1) (ha : a.Proper P) (hp : p ∈ P) (hn : p ∉ a.pts) :
    ink a p=fullInk a p := by
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hn
  simp only [ink,fan,fullInk,code_chord (hu _ ha.1) (hu _ hp) h₁.symm,
    code_chord (hu _ ha.2.1) (hu _ hp) h₂.symm,
    code_chord (hu _ ha.2.2.1) (hu _ hp) h₃.symm]

theorem rotate_full (a : Tri) (u p : ℂ) :
    fullInk (rotateTri u a) p=fullInk a (u*p) := by
  simp only [fullInk,rotateTri,Prod.mk.injEq,neg_inj]
  exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩

theorem modelRows.bound (h : modelRows P I T l D) (cfg : Config P I T) :
    (colors P I T).card ≤ D*P.card := by
  obtain ⟨hu,hr,M,_,hc,he⟩ := h
  have ht : colors P I T ⊆ M.biUnion (fun j => P.image (fullInk (T j))) := by
    intro w hw
    obtain ⟨⟨i,p⟩,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨hj,hp,hn⟩ := at_row.mp hi
    obtain ⟨j,hj',u,hu',he⟩ := he i hj
    change ink (T i) p ∈ _
    rw [recover_ink hu (cfg.proper i hj) hp hn,he,rotate_full]
    exact mem_biUnion.mpr ⟨j,hj',mem_image_of_mem _ (hr u hu' p hp)⟩
  exact (card_le_card ht).trans ((card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le)).trans
    (Nat.mul_le_mul_right _ hc))

end CompleteViews

end Directions
