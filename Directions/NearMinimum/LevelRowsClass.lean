module

public import Directions.NearMinimum.LevelRowsFilled

/-!
# Exact restricted products for a saturated triangle shape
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

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

structure FullShape (X W V H : Finset G) : Prop where
  group : IsFiniteSubgroup H
  action : ∀ u∈H, ∀ x∈X, u*x∈X
  ratios : V ⊆ H
  count : V.card=3
  origin : 1∈V
  read : ∀ z, z∈W ↔ ∃ a∈X, ∃ x∈X, x/a∉V ∧ a*x=z

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem outside_iff (hi : i∈I) (hp : p∈P) :
    p ∉ (T i).pts ↔ c.point p / c.point (T i).a ∉ three (profile c (T i)) := by
  obtain ⟨ha,hb,hc,_⟩ := cfg.proper _ hi
  have ht {x} (hx : x∈P) : c.point p=c.point x ↔ p=x :=
    ⟨c.inj hp hx,congrArg c.point⟩
  simp only [three,profile,mem_insert,mem_singleton,div_eq_one,div_left_inj,
    ht ha,ht hb,ht hc,Tri.pts]

theorem products_exact (z : G) :
    z∈products c I T e₀ ↔
      ∃ a∈starts c I T e₀, ∃ x∈points c, x/a ∉ three e₀ ∧ a*x=z := by
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨⟨i,p⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hp,hn⟩ := at_row.mp h
    have he' : profile c (T i)=e₀ := (reading c (cfg.proper _ hi) hp hn).symm.trans he
    exact ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he'⟩,rfl⟩,_,mem_image_of_mem _ hp,
      he' ▸ (outside_iff cfg c hi hp).mp hn,
      (c.prod _ (cfg.proper _ hi).1 _ hp (Tri.outside hn).1.symm).symm⟩
  rintro ⟨a,ha,x,hx,hn,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hj,he⟩ := mem_filter.mp hi
  have hn' := (outside_iff cfg c hj hp).mpr (by rwa [he])
  exact mem_image.mpr ⟨_,bucket_mem cfg c hi hp hn',
    c.prod _ (cfg.proper _ hj).1 _ hp (Tri.outside hn').1.symm⟩

theorem full_shape (hsq : SquareBound G) (h : Flat P I T d)
    (he : e₀ ∈ labels c I T) :
    FullShape (points c) (products c I T e₀) (three e₀) (points c).mulStabilizer := by
  refine ⟨stabilizer_group (h.points_pos c),fun _ ht =>
    (stabilizer_iff (h.points_pos c)).mp ht,
    flat_periods cfg c hsq h he,effective cfg c he,three_one _,?_⟩
  intro z
  rw [products_exact cfg c,flat_starts cfg c hsq h he]


end Board

end CompleteViews

end Directions
