module

public import Directions.NearMinimum.TwoMissing

/-!
# Orienting the two missing products

Taking their unique square roots in the odd group, order them so the
second divided by the first lies in the upper half-plane. Rotate the
chosen lift of the first square root to 1.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon Symmetry

variable {a : ℕ} {u v d x y : ℂ} {f h : ℂ → Bool}

structure Normal (a : ℕ) (d : ℂ) (f : ℂ → Bool) : Prop where
  top : d ∈ upper a
  start : f 1 = true
  first : Absent a f 1
  last : Absent a f (d^2)

theorem top_mem (hd : d ∈ upper a) : d ∈ roots a := (mem_erase.mp (mem_filter.mp hd).1).2

theorem top_ne (hd : d ∈ upper a) : d ≠ 1 := (mem_erase.mp (mem_filter.mp hd).1).1

theorem sq_ne (ho : Odd a) (hd : d ∈ upper a) : (1 : ℂ) ≠ d^2 := by
  intro he
  exact top_ne hd (sq_inj ho (top_mem hd) (one_mem_roots ho.pos) (by rw [one_pow,he]))

theorem Normal.gaps (h : Normal a d f) (ho : Odd a) : lost a f = {1,d^2} :=
  exactly ho h.first h.last (sq_ne ho h.top)

theorem Normal.directions (h : Normal a d f) (ho : Odd a) :
    (lines (shape a f)).card + 2 = 2*a := realize ho h.first h.last (sq_ne ho h.top)

def rebase (f : ℂ → Bool) (u x : ℂ) := decide (f (u*x) = f u)

theorem rebase_eq : rebase f u x = rebase f u y ↔ f (u*x) = f (u*y) := by
  unfold rebase
  cases f (u*x) <;> cases f (u*y) <;> cases f u <;> decide

theorem rebase_pick (f : ℂ → Bool) (u x : ℂ) :
    pick f u * pick (rebase f u) x = pick f (u*x) := by
  unfold pick rebase
  cases f (u*x) <;> cases f u <;> simp

theorem rebase_class (ho : Odd a) (hu : u ∈ roots a) (f : ℂ → Bool) :
    affineClass (shape a (rebase f u)) = affineClass (shape a f) := by
  have hc := unit_ne (boundary_unit ho f _ (pick_mem f hu))
  refine affineClass_eq_iff.mpr ⟨rotation (pick f u),?_⟩
  rw [shape,shape,image_insert,rotation_apply hc,mul_zero]
  congr 1
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [rotation_apply hc,rebase_pick]
    exact pick_mem _ (mul_mem_roots ho.pos hu hx)
  rw [card_image_of_injective _ (rotation _).injective,boundary_card ho,boundary_card ho]

theorem rebase_normal (ho : Odd a) (hu : u ∈ roots a)
    (hf : Absent a f (u^2)) (hg : Absent a f (v^2)) (ht : v/u ∈ upper a) :
    Normal a (v/u) (rebase f u) := by
  have hn := unit_ne (roots_unit ho.pos hu)
  refine ⟨ht,by simp [rebase],⟨one_mem_roots ho.pos,?_⟩,⟨sq_mem ho (top_mem ht),?_⟩⟩
  · intro x hx y hy hne he
    rw [Ne,rebase_eq]
    apply hf.2 _ (mul_mem_roots ho.pos hu hx) _ (mul_mem_roots ho.pos hu hy)
      (fun e => hne (mul_left_cancel₀ hn e))
    rw [mul_mul_mul_comm,he,mul_one,pow_two]
  intro x hx y hy hne he
  rw [Ne,rebase_eq]
  apply hg.2 _ (mul_mem_roots ho.pos hu hx) _ (mul_mem_roots ho.pos hu hy)
    (fun e => hne (mul_left_cancel₀ hn e))
  rw [mul_mul_mul_comm,he,← pow_two,← mul_pow,mul_div_cancel₀ _ hn]

theorem normalize (ho : Odd a) (hc : (lost a f).card = 2) :
    ∃ d h, Normal a d h ∧ affineClass (shape a h) = affineClass (shape a f) := by
  obtain ⟨r,hr,s,hs,hrs⟩ := one_lt_card.mp (by omega : 1 < (lost a f).card)
  rw [lost_iff ho] at hr hs
  obtain ⟨u,hu,rfl⟩ := exists_sqrt_root ho hr.1
  obtain ⟨v,hv,rfl⟩ := exists_sqrt_root ho hs.1
  have hn := unit_ne (roots_unit ho.pos hu)
  have ht : v/u ∈ puncture a :=
    mem_erase.mpr ⟨fun e => hrs (by rw [(div_eq_one_iff_eq hn).mp e]),quotient ho hv hu⟩
  rcases choose_upper ho ht with h|h
  · exact ⟨_,_,rebase_normal ho hu hr hs h,rebase_class ho hu f⟩
  rw [inv_div] at h
  exact ⟨_,_,rebase_normal ho hv hs hr h,rebase_class ho hv f⟩

end EvenRim

end Directions
