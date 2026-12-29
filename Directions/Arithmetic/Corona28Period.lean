module

public import Directions.Arithmetic.Corona28Patterns
public import Directions.Occupancy.Five
public import Directions.Conic.PetalPeriod
public import Directions.Conic.SpinFill

/-!
# Stabilizers of a product set and the ambient order of the centred model
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals

variable {P Q R S D : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}
    {A B H X : Finset ℂˣ}

theorem full_order (hb : B.Nonempty) :
    Exact (coords B) B.mulStabilizer.card := by
  let H := B.mulStabilizer
  have hg := Phase.period_group hb
  intro c
  rw [←hg.coords_eq_roots]
  constructor
  · intro hc
    have hn : c≠0 := by
      obtain ⟨x,hx⟩ := hb
      obtain ⟨v,_,he⟩ := mem_image.mp (hc _ (mem_coords.mpr hx))
      exact (mul_ne_zero_iff.mp (he ▸ v.ne_zero : c*(x:ℂ)≠0)).1
    let d := Units.mk0 c hn
    have ht : d • B = translate d B := by
      ext
      rw [mem_smul_finset,mem_translate_iff]
      rfl
    have hd : d∈H := by
      rw [show H=B.mulStabilizer from rfl,mem_mulStabilizer_iff hb,ht]
      refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_translate ..).ge
      intro x hx
      exact mem_coords.mp (hc _ (mem_coords.mpr hx))
    exact mem_coords.mpr hd
  intro hc x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  have ht : v*w ∈ B := by
    rw [mul_comm,←mul_mulStabilizer_eq_self hb]
    exact mul_mem_mul hw hv
  exact mem_coords.mpr ht

theorem exact_neg (hs : Exact D h) : Exact (D.image (-·)) h := by
  intro c
  rw [←hs c]
  constructor
  · intro hc x hx
    obtain ⟨w,hw,he⟩ := mem_image.mp (hc _ (mem_image_of_mem _ hx))
    rw [mul_neg,neg_inj] at he
    exact he ▸ hw
  intro hc z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,hc w hw,(mul_neg ..).symm⟩

theorem wheel_roots (hq : 2≤q) (hh : 0<h) :
    wheel q h ⊆ roots (2*(q*h)) := by
  have hp : 0<2*(q*h) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hh)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [mem_roots hp,(even_two_mul _).neg_pow]
  exact (mem_roots hp).mp (mem_sdiff.mp hy).1

end Directions.Corona
