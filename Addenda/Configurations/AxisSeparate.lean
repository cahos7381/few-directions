module

public import Addenda.Configurations.AxisShort

/-!
# Irreducibility for an axis outside the polygon directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Atoms

variable {S T : Finset Mark} {i j f g : Mark} {K : ℕ}


theorem no_neg (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (he : X ∈ remainder A u)
    (hx : x ∈ X) (hy : y ∈ X) : x+y ≠ 0 := by
  intro e
  have hn := unit_ne (q.unit _ ((mem_rem.mp he).1 hx))
  have h : y = -x := eq_neg_of_add_eq_zero_right e
  have hd : x ≠ y := fun g => hn (neg_eq_self.mp (h.symm.trans g.symm))
  apply q.part ha he (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hd)
  simp [moment,h,show x ≠ -x by rwa [h] at hd]

theorem separate (hh : 0 < h) (hp : p ∉ roots h) (hx : x ∈ roots h) (hy : y ∈ roots h) :
    p*x ≠ y := by
  intro e
  have hz := mul_mem_roots hh hy (inv_mem_roots hh hx)
  rw [←e,mul_assoc,mul_inv_cancel₀ (unit_ne (roots_unit hh hx)),mul_one] at hz
  exact hp hz

theorem regular (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (he : X ∈ remainder A u)
    (hh : 0 < h) (hv : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h) :
    Regular X (code u) := by
  have ht := (mem_rem.mp he).1.trans hr
  have hr' := products hh ht
  have hn : ‖code u‖ = 1 := code_norm (fun h => q.diff (by simp [h]))
  have ha' (x) (hx : x ∈ X) : productOf X/x ∈ roots h := by
    rw [div_eq_mul_inv];exact mul_mem_roots hh hr' (inv_mem_roots hh (ht hx))
  have nz (x) (hx : x ∈ X) := unit_ne (roots_unit hh (ht hx))
  refine ⟨(mem_rem.mp he).2.1,fun i hi => nz _ (mem_marks.mp hi),
    fun i hi => val_norm hn (roots_unit hh (mon_mem hh ht hr' hi)),
    by rw [total,q.whole ha he],?_,?_⟩
  · rintro ⟨x,s⟩ hx ⟨y,t⟩ hy
    replace hx : x ∈ X := mem_marks.mp hx
    replace hy : y ∈ X := mem_marks.mp hy
    have hxy := no_neg q ha he hx hy
    cases s <;> cases t <;> simp only [val,mon,ite_true,Bool.false_eq_true,ite_false,one_mul]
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
  cases s <;> simp [val,mon,rev,hs,Ne.symm hs]

end Atoms

end Trace

end Directions
