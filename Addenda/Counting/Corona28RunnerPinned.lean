module

public import Addenda.Counting.Corona28RunnerRigid

/-!
# Exact counts of roots pinned at a uniquely represented product
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


/-- Critical square roots with a specified point b whose square has
no other representation. -/
def pinned (S : Finset ℂ) (b : ℂ) := (catalogue S).filter (fun Y => Alone Y b)

theorem in_pinned (ht : UnitSet T) (ho : Odd T.card) :
    X∈pinned T b ↔ Solution X T ∧ Alone X b := by
  rw [pinned,mem_filter,in_catalogue ht ho]

theorem pinned_single (s : Solution X T) (f : Alone X b) (hr : Reduced X)
    (hn : T≠layer T.card (b^2)) : (pinned T b).card=1 := by
  have ht : UnitSet T := by rw [←s.labels];exact s.unit.prod s.unit
  have he : X∈pinned T b := (in_pinned ht s.odd).mpr ⟨s,f⟩
  exact le_antisymm (reduced_pinned s f hr hn fun _ => (in_pinned ht s.odd).mp)
    (card_pos.mpr ⟨X,he⟩)

theorem pinned_one (r : ℕ) :
    (pinned (roots (2*r+1)) 1).card=2^r := by
  have hp : 0<2*r+1 := by omega
  have ht : UnitSet (roots (2*r+1)) := fun _ hx => roots_unit hp hx
  have ho : Odd (roots (2*r+1)).card := by rw [card_roots hp];exact ⟨r,by omega⟩
  have he : pinned (roots (2*r+1)) 1=sprays 1 r := by
    ext X
    rw [in_pinned ht ho,pinned_identity,sprays,mem_image]
    simp only [spray_one]
  rw [he,spray_count (by decide)]

theorem alone_scale (f : Alone X b) (ha : a≠0) : Alone (shift a X) (a*b) := by
  refine ⟨mem_shift.mpr ⟨_,f.1,rfl⟩,?_⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_shift.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_shift.mp hy
  rw [mul_mul_mul_comm, mul_mul_mul_comm a b] at he
  rw [f.2 _ hu _ hv (mul_left_cancel₀ (mul_ne_zero ha ha) he)]

theorem pinned_scale (ht : UnitSet T) (ho : Odd T.card) (ha : ‖a‖=1) (b : ℂ) :
    (pinned (shift (a^2) T) (a*b)).card=(pinned T b).card := by
  have hn := unit_ne ha
  have hi : ‖a⁻¹‖=1 := by rw [norm_inv,ha,inv_one]
  have hu := unit_shift (by rw [norm_pow,ha,one_pow] : ‖a^2‖=1) ht
  have hv : Odd (shift (a^2) T).card := by rwa [shift_size (pow_ne_zero _ hn)]
  symm
  apply card_bij' (fun X _ => shift a X) (fun Y _ => shift a⁻¹ Y)
  · intro X hx
    obtain ⟨s,f⟩ := (in_pinned ht ho).mp hx
    exact (in_pinned hu hv).mpr ⟨s.scale ha,alone_scale f hn⟩
  · intro X hx
    obtain ⟨s,f⟩ := (in_pinned hu hv).mp hx
    have g := s.scale hi
    have h := alone_scale f (inv_ne_zero hn)
    rw [shift_comp,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),shift_one] at g
    rw [inv_mul_cancel_left₀ hn] at h
    exact (in_pinned ht ho).mpr ⟨g,h⟩
  · intro X _
    rw [shift_comp,inv_mul_cancel₀ hn,shift_one]
  intro Y _
  rw [shift_comp,mul_inv_cancel₀ hn,shift_one]

theorem pinned_full (hb : ‖b‖=1) (r : ℕ) :
    (pinned (layer (2*r+1) (b^2)) b).card=2^r := by
  have hp : 0<2*r+1 := by omega
  have ht : UnitSet (roots (2*r+1)) := fun _ hx => roots_unit hp hx
  have ho : Odd (roots (2*r+1)).card := by rw [card_roots hp];exact ⟨r,by omega⟩
  have he := pinned_scale ht ho hb 1
  rw [mul_one,pinned_one] at he
  exact he

theorem pinned_odd_full (hb : ‖b‖=1) (hk : 0<k)
    (he : T=layer (2*k-1) (b^2)) : (pinned T b).card=2^(k-1) := by
  rw [he,show 2*k-1=2*(k-1)+1 by omega,pinned_full hb]

end Directions.Corona
