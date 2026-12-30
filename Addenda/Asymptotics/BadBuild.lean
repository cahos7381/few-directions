module

public import Addenda.Asymptotics.BadRepeat

/-!
# No two marked terms cancel on a non-polygon axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}
theorem assemble (hh : 0 < h) (hv : Even h) (hp : p ∉ roots h) (hn : ‖p‖ = 1)
    (hs : X.card ≤ 3) (ht : X ⊆ roots h) (hr' : r ∈ roots h)
    (hw : ∀ t ∈ X, 0 < W t) (hc : ∑ i ∈ marks X, W i.1 = 8)
    (he : ∑ i ∈ marks X, bill p r W i = 0) (ho : ∀ {x y : ℂ}, x ∈ X → y ∈ X → x+y ≠ 0) :
    Packet X p r W := by
  have ha' (x) (hx : x ∈ X) : r/x ∈ roots h := by
    rw [div_eq_mul_inv];exact mul_mem_roots hh hr' (inv_mem_roots hh (ht hx))
  have nz (x) (hx : x ∈ X) := unit_ne (roots_unit hh (ht hx))
  refine ⟨hs,fun i hi => nz _ (mem_marks.mp hi),
    fun i hi => val_norm hn (roots_unit hh (mon_mem hh ht hr' hi)),
    fun _ hi => hw _ (mem_marks.mp hi),hc,he,?_,?_⟩
  · rintro ⟨x,s⟩ hx ⟨y,t⟩ hy
    replace hx : x ∈ X := mem_marks.mp hx
    replace hy : y ∈ X := mem_marks.mp hy
    have hxy := ho hx hy
    cases s <;> cases t <;> simp only [Atoms.val,mon,ite_true,Bool.false_eq_true,ite_false,one_mul]
    · intro e
      have h₁ := nz _ hx
      have h₂ := nz _ hy
      have h₃ := unit_ne (roots_unit hh hr')
      field_simp at e
      rw [mul_zero,mul_eq_zero,add_comm y] at e
      exact hxy (e.resolve_left h₃)
    · exact fun e => separate hh hp (ht hy) (Moving.neg_root hh hv (ha' _ hx))
        (eq_neg_of_add_eq_zero_right e)
    · exact fun e => separate hh hp (ht hx) (Moving.neg_root hh hv (ha' _ hy))
        (eq_neg_of_add_eq_zero_left e)
    rw [←mul_add]
    exact mul_ne_zero (unit_ne hn) hxy
  rintro ⟨x,s⟩ hx
  replace hx : x ∈ X := mem_marks.mp hx
  have hs := separate hh hp (ht hx) (ha' _ hx)
  cases s <;> simp [Atoms.val,mon,rev,hs,Ne.symm hs]


theorem no_opp (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : x+y ≠ 0) (hb : x+z ≠ 0) (hc : y+z ≠ 0) :
    ∀ {s t : ℂ}, s ∈ ({x,y,z} : Finset ℂ) → t ∈ ({x,y,z} : Finset ℂ) → s+t ≠ 0 := by
  have hi (u : ℂ) (hu : u ≠ 0) : u+u ≠ 0 := by rw [←two_mul];exact mul_ne_zero (by norm_num) hu
  have hd : y+x ≠ 0 := by rwa [add_comm]
  have he : z+x ≠ 0 := by rwa [add_comm]
  have hf : z+y ≠ 0 := by rwa [add_comm]
  intro s t hs ht
  simp only [mem_insert,mem_singleton] at hs ht
  rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> first | assumption | exact hi _ (by assumption)

theorem make (hh : 0 < h) (hv : Even h) (hp : p ∉ roots h) (hn : ‖p‖ = 1)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h)
    (ha : x+y ≠ 0) (hb : x+z ≠ 0) (hc : y+z ≠ 0) (he : vertexSum x x y z p = 0) :
    Packet {x,y,z} p (x^2*y*z) (multiplicity x y z) := by
  have h₁ := unit_ne (roots_unit hh hx)
  have h₂ := unit_ne (roots_unit hh hy)
  have h₃ := unit_ne (roots_unit hh hz)
  have ht : ({x,y,z} : Finset ℂ) ⊆ roots h := insert_subset hx
    (insert_subset hy (singleton_subset_iff.mpr hz))
  have hr : x^2*y*z ∈ roots h := by
    rw [pow_two]
    exact mul_mem_roots hh (mul_mem_roots hh (mul_mem_roots hh hx hx) hy) hz
  exact assemble hh hv hp hn card_le_three ht hr (fun _ hu => positive hu) (mass x y z)
    (full h₁ h₂ h₃ he) (no_opp h₁ h₂ h₃ ha hb hc)

end Tangencies

end Trace

end Directions
