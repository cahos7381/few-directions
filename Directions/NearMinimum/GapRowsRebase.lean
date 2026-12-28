module

public import Directions.NearMinimum.GapRowsAllowance
public import Directions.NearMinimum.RidgeRowsDefect
public import Directions.NearMinimum.ShortRowsRestricted

/-!
# Recenter a large coset without leaving the parameter group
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

def rebase (c : Duo.Parameters P G) (z : G) : Duo.Parameters P G where
  point := fun x => c.point x/z
  inj := fun _ hx _ hy h => c.inj hx hy (div_left_inj.mp h)
  dir := fun w => c.dir w/(z*z)
  rev := fun t => c.rev (t*(z*z))
  prod := by
    intro x hx y hy h
    rw [c.prod x hx y hy h,div_mul_div_comm]
  back := by
    intro x hx y hy h
    rw [div_mul_div_comm,div_mul_cancel,c.back x hx y hy h]

theorem recenter {c : Duo.Parameters P G}
    (hy : Hull A' (points c) W' H' Y') (hc : Y'.card=H'.card) (hz : z' ∈ Y') :
    points (rebase c z') ⊆ H' := by
  have he : translate z' H'=Y' := by
    apply eq_of_subset_of_card_le _ (by rw [card_translate,hc])
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_translate_iff.mp ht
    rw [mul_comm]
    exact hy.invariant u hu z' hz
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  apply shifted.mp
  rw [he]
  exact hy.sub (mem_image_of_mem _ hx)
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem almost_full (hd : 2≤D) (hs : Last P I D) (hc : (colors P I T).card < D*P.card)
    (he : e₀ ∈ labels c I T) :
    ∃ e ∈ (labels c I T).erase e₀, (bucket c I T e).card ≤ P.card+2 := by
  by_contra! h
  let S := (labels c I T).erase e₀
  have hu : S.card=D-1 := by rw [card_erase_of_mem he,exact_labels cfg c hs hc.le]
  have h₁ : S.card*(P.card+3) ≤ ∑ u ∈ S, (bucket c I T u).card := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum h
  have h₂ : S.card*P.card+P.card=D*P.card := by
    rw [←add_one_mul,hu,Nat.sub_add_cancel (show 1≤D by omega)]
  have h₃ := bucket_le cfg c he
  rw [color_sum cfg c,←add_sum_erase _ _ he] at hc
  rw [mul_add] at h₁
  dsimp only [S] at h₁ h₂ hu
  omega

include c in
theorem seated (hsq : SquareBound G) (hd : 2≤D) (hs : Last P I D)
    (hc : (colors P I T).card < D*P.card) :
    ∃ (c' : Duo.Parameters P G) (H : Finset G), IsFiniteSubgroup H ∧
      points c' ⊆ H ∧ H.card≤P.card+2 := by
  obtain ⟨e,he,_,hh⟩ := short_class cfg c hsq hs hc
  obtain ⟨e',he',hh'⟩ := almost_full cfg c hd hs hc he
  have h₁ := other_large cfg c hs hc.le he he'
  have h₂ := hs.1
  obtain ⟨H,Y,h⟩ := orbit_hull cfg c hsq (s:=2) (by omega) hh'
  have h₃ := h.wide
  have h₄ := h.size
  have h₅ := card_le_card h.sub
  rw [starts_size cfg] at h₃
  rw [products_size cfg] at h₄
  rw [points_size] at h₅
  have ht := Nat.eq_of_dvd_of_lt_two_mul (by omega) h.divisible (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<Y.card by omega)
  exact ⟨rebase c z,H,h.group,recenter h ht hz,by omega⟩


end Board

end CompleteViews

end Directions
