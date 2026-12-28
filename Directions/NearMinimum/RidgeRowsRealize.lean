module

public import Directions.NearMinimum.RidgeRowsWindow

/-!
# The first-coordinate product set for a single row class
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

def points (c : Duo.Parameters P G) := P.image c.point

def starts (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) (e : G × G) :=
  (flock c I T e).image fun i => c.point (T i).a

def products (c : Duo.Parameters P G) (I : Finset ℕ) (T : ℕ → Tri) (e : G × G) :=
  (bucket c I T e).image fun w => c.dir w.1

theorem points_size (c : Duo.Parameters P G) : (points c).card=P.card :=
  card_image_of_injOn c.inj

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem starts_sub : starts c I T e₀ ⊆ points c :=
  image_subset_iff.mpr (fun i hi => mem_image_of_mem c.point (cfg.proper i (mem_filter.mp hi).1).1)

theorem starts_size : (starts c I T e₀).card=(flock c I T e₀).card :=
  card_image_of_injOn (first_inj cfg c e₀)

theorem supports (e₀ : G × G) : Supports (starts c I T e₀) (points c) (products c I T e₀) e₀ := by
  intro a ha x hx h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hj,he⟩ := mem_filter.mp hi
  have hh : p ∈ (T i).pts := by
    by_contra hn
    exact h (mem_image.mpr ⟨_,bucket_mem cfg c hi hp hn,
      c.prod _ (cfg.proper _ hj).1 _ hp (Tri.outside hn).1.symm⟩)
  rw [←he,profile]
  simp only [div_mul_cancel]
  simp only [Tri.pts,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl <;> simp

theorem decode (hw : w₀ ∈ bucket c I T e₀) :
    w₀ = (c.rev (c.dir w₀.1),c.rev (e₀.1*c.dir w₀.1),c.rev (e₀.2*c.dir w₀.1)) := by
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  rw [←he,signature]
  simp only [div_mul_cancel]
  obtain ⟨⟨i,p⟩,hh,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hp,hn⟩ := at_row.mp hh
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hn
  obtain ⟨ha,hb,hc,_⟩ := cfg.proper _ hi
  simp only [label,ink,fan,c.prod _ ha _ hp h₁.symm,c.prod _ hb _ hp h₂.symm,
    c.prod _ hc _ hp h₃.symm,c.back _ ha _ hp h₁.symm,c.back _ hb _ hp h₂.symm,
    c.back _ hc _ hp h₃.symm]

theorem products_size : (products c I T e₀).card=(bucket c I T e₀).card := by
  apply card_image_of_injOn
  intro u hu v hv he
  change c.dir u.1=c.dir v.1 at he
  exact (decode cfg c hu).trans (by rw [he]; exact (decode cfg c hv).symm)


end Board

end CompleteViews

end Directions
