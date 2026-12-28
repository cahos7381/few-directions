module

public import Directions.NearMinimum.ShortRowsLift

/-!
# Recovering the missing vertices of the circular model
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

theorem one_start (c : Duo.Parameters P G) (hh : flock c I T e₀=I) (hj : j ∈ I) :
    c.point (T j).a ∈ starts c I T e₀ ∧ profile c (T j)=e₀ :=
  ⟨mem_image.mpr ⟨j,hh.symm.subset hj,rfl⟩,(mem_filter.mp (hh.symm.subset hj)).2⟩

theorem rotate_hull (cfg : Config P I T) (hu : ∀ x ∈ P, ‖x‖=1)
    (hn : 2*s+10<P.card) (hr : 2*s+19≤I.card) (hc : (colors P I T).card ≤ P.card+s) :
    ∃ (Y : Finset ℂ) (l : ℕ), P ⊆ Y ∧ I.card ≤ l ∧ l ∣ Y.card ∧
      (colors P I T).card=Y.card ∧ modelRows Y I T l 1 := by
  let c := Duo.circle hu
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨H,Y,h,hw,he⟩ := single_hull cfg c square_bound_units hn hr hc hi
  obtain ⟨hy,h₁,h₂⟩ := hull_lift hu h
  refine ⟨coords Y,H.card,hy,hw,by rw [card_coords];exact h.divisible,by rwa [card_coords],
    h₁,h₂,{i},singleton_subset_iff.mpr hi,by simp,?_⟩
  have hf := (single cfg c hn hc hi).1
  have hs (j) (hj : j ∈ I) : c.point (T j).a ∈ starts c I T (profile c (T i)) :=
    (one_start c hf hj).1
  intro j hj
  let u := c.point (T j).a/c.point (T i).a
  have ht : u ∈ H := h.ratios _ (hs j hj) _ (hs i hi)
  have he' := (one_start c hf hj).2
  have hm : u*c.point (T i).a=c.point (T j).a := div_mul_cancel ..
  refine ⟨i,mem_singleton_self _,u,?_,converts hu (cfg.proper _ hj) (cfg.proper _ hi)
    ⟨hm,scale_proportional c he' hm⟩⟩
  rw [←h.group.coords_eq_roots]
  exact mem_coords.mpr ht

end Board

end CompleteViews

end Directions
