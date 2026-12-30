/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveTypeOne

/-!
# Changing the input phase, output phase and output orientation
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {h k : ℕ} {F G H : Form} {u v x y : ℂ}

def flip (b : Bool) (z : ℂ) : ℂ := if b then z⁻¹ else z

theorem flip_pow (b : Bool) (hx : x^h=1) : (flip b x)^h=1 := by
  cases b <;> simp [flip,inv_pow,hx]

theorem flip_ne (b : Bool) (hx : x≠0) : flip b x≠0 := by
  cases b <;> simp [flip,hx]

theorem flip_neg (b : Bool) (x : ℂ) : flip b (-x)= -flip b x := by
  cases b <;> simp [flip]

structure Relation (h : ℕ) (F G : Form) where
  u : ℂ
  v : ℂ
  reverse : Bool
  left : u^h=1
  right : v^h=1
  pair : ∀ x y : ℂ, x≠0 → y≠0 → (F.Holds x y ↔ G.Holds (u*x) (v*flip reverse y))

def Alone (h : ℕ) (F : Form) : Prop :=
  ∀ x y : ℂ,x^h=1 → y^h=1 → F.Holds x y → ¬F.Holds (-x) (-y)

theorem alone_iff (hf : F.Proper) (hh : 0<h) :
    Alone h F ↔ ∀ x∈dom F h,¬F.Holds (-x) (-value F x) := by
  constructor
  · intro a x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    rw [value_eq hf he]
    exact a x y ((mem_roots hh).mp hx) ((mem_roots hh).mp hy) he
  intro a x y hx hy he hno
  exact a x (mem_filter.mpr ⟨(mem_roots hh).mpr hx,y,(mem_roots hh).mpr hy,he⟩)
    (by rwa [value_eq hf he])

namespace Relation
variable (r : Relation h F G)

def scale (hh : 0<h) (hu : u^h=1) (hv : v^h=1) : Relation h F (F.scale u v) where
  u := u⁻¹
  v := v⁻¹
  reverse := false
  left := by rw [inv_pow,hu,inv_one]
  right := by rw [inv_pow,hv,inv_one]
  pair := fun _ _ _ _ => by
    rw [Form.scale_iff,mul_inv_cancel_left₀ (unit_ne (root_unit hh hu)),
      mul_inv_cancel_left₀ (unit_ne (root_unit hh hv))];rfl

def trans (s : Relation h G H) (hh : 0<h) : Relation h F H where
  u := s.u*r.u
  v := s.v*flip s.reverse r.v
  reverse := xor s.reverse r.reverse
  left := by rw [mul_pow,s.left,r.left,mul_one]
  right := by rw [mul_pow,s.right,flip_pow _ r.right,mul_one]
  pair := by
    intro x y hx hy
    rw [r.pair x y hx hy,s.pair _ _ (mul_ne_zero (unit_ne (root_unit hh r.left)) hx)
      (mul_ne_zero (unit_ne (root_unit hh r.right)) (flip_ne _ hy)),mul_assoc s.u]
    have he : s.v*flip s.reverse (r.v*flip r.reverse y)=
        s.v*flip s.reverse r.v*flip (xor s.reverse r.reverse) y := by
      cases hs : s.reverse <;> cases hr : r.reverse <;> simp [flip,mul_assoc,mul_comm,mul_left_comm]
    rw [he]

def symm (hh : 0<h) : Relation h G F where
  u := r.u⁻¹
  v := (flip r.reverse r.v)⁻¹
  reverse := r.reverse
  left := by rw [inv_pow,r.left,inv_one]
  right := by rw [inv_pow,flip_pow _ r.right,inv_one]
  pair := by
    intro x y hx hy
    have hv := unit_ne (root_unit hh r.right)
    rw [r.pair _ _ (mul_ne_zero (inv_ne_zero (unit_ne (root_unit hh r.left))) hx)
      (mul_ne_zero (inv_ne_zero (flip_ne _ hv)) (flip_ne _ hy)),
      mul_inv_cancel_left₀ (unit_ne (root_unit hh r.left))]
    have he : r.v*flip r.reverse ((flip r.reverse r.v)⁻¹*flip r.reverse y)=y := by
      cases hr : r.reverse <;> simp [flip,mul_comm] <;> field_simp
    rw [he]

def lift (hd : h∣k) : Relation k F G where
  u := r.u
  v := r.v
  reverse := r.reverse
  left := by obtain ⟨a,rfl⟩ := hd;rw [pow_mul,r.left,one_pow]
  right := by obtain ⟨a,rfl⟩ := hd;rw [pow_mul,r.right,one_pow]
  pair := r.pair

include r
theorem card_le (hh : 0<h) : (dom F h).card≤(dom G h).card := by
  refine card_le_card_of_injOn (r.u*·) ?_
    (mul_right_injective₀ (unit_ne (root_unit hh r.left))).injOn
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mul_mem_roots hh ((mem_roots hh).mpr r.left) hx, _,
    mul_mem_roots hh ((mem_roots hh).mpr r.right)
      ((mem_roots hh).mpr (flip_pow _ ((mem_roots hh).mp hy))),
    (r.pair _ _ (unit_ne (roots_unit hh hx)) (unit_ne (roots_unit hh hy))).mp he⟩

theorem card (hh : 0<h) : (dom F h).card=(dom G h).card :=
  (r.card_le hh).antisymm ((r.symm hh).card_le hh)

theorem alone (hh : 0<h) (ha : Alone h G) : Alone h F := by
  intro x y hx hy he h
  have hn := unit_ne (root_unit hh hx)
  have hn' := unit_ne (root_unit hh hy)
  refine ha (r.u*x) (r.v*flip r.reverse y) (by rw [mul_pow,r.left,hx,mul_one])
    (by rw [mul_pow,r.right,flip_pow _ hy,mul_one]) ((r.pair x y hn hn').mp he) ?_
  rw [←mul_neg,←mul_neg,←flip_neg]
  exact (r.pair _ _ (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hn')).mp h

end Relation
end Panel
end Fu

end Directions.BandGap.Lift
