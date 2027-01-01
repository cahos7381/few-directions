/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreFlag

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! Transport the unit translation along a consecutive stack of affine images. -/

variable {A : Finset ℂ} {f : ℂ → ℂ} {q : ℂ} {e n j : ℕ}

def row (A : Finset ℂ) (f : ℂ → ℂ) (n : ℕ) := A.image f^[n]

theorem translate_image (A : Finset ℂ) (t u : ℂ) (hi : Function.Injective f)
    (h : ∀ x, f (x+t)=f x+u) :
    (ends (A.image f) u).card = (ends A t).card := by
  have he : ((·+u) ∘ f) = f ∘ (·+t) := funext fun x => (h x).symm
  rw [ends,ends,image_image,he,←image_image,←image_sdiff _ _ hi,card_image_of_injective _ hi]

theorem row_step (hf : Function.Injective f) (hq : ∀ x y, f (x+y)=f x+q*y)
    (h : Step A e 1) (j : ℕ) : (ends (row A f j) (q^j)).card ≤ e := by
  have hh (j : ℕ) (x : ℂ) : f^[j] (x+1)=f^[j] x+q^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,hq,pow_succ',Function.iterate_succ_apply']
  rw [row,translate_image A 1 (q^j) (hf.iterate j) (hh j)]
  exact h.2

theorem row_inter (h : Near A e f) (n j : ℕ) :
    A.card ≤ (row A f n ∩ row A f (n+j)).card + j*e := by
  have hi := h.1.iterate n
  have he : row A f n ∩ row A f (n+j) = (A ∩ row A f j).image f^[n] := by
    rw [image_inter _ _ hi,row,row,row,image_image,Function.iterate_add]
  rw [he,card_image_of_injective _ hi,inter_comm]
  have hd := card_inter_add_card_sdiff (row A f j) A
  have hv : (row A f j).card = A.card := card_image_of_injective _ (h.1.iterate j)
  have hu : (row A f j \ A).card ≤ j*e := (h.pow j).2
  omega

def distance (n j : ℕ) := n-j+(j-n)

theorem row_overlap (h : Near A e f) (n j : ℕ) :
    A.card ≤ (row A f n ∩ row A f j).card + distance n j*e := by
  by_cases hn : n≤j
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show distance n (n+r) = r from by unfold distance;omega]
    exact row_inter h n r
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
  rw [show distance (j+r) j = r from by unfold distance;omega,inter_comm]
  exact row_inter h j r

theorem row_entropy (h : Near A e f) (hq : q≠0) (hf : ∀ x y, f (x+y)=f x+q*y)
    {p : ℕ} (ht : Step A p 1) (hp : 0<p) (hk : p≤A.card) (n j : ℕ) :
    (A.card:ℝ)*Real.log ((A.card:ℝ)/p) -
        (distance n j:ℝ) * e * (Real.log ((A.card:ℝ)/p)+1) ≤
      entropy (row A f n) (axis q j) := by
  refine lower (B:=row A f j) (AddSubgroup.mem_zmultiples (q^j))
    (pow_ne_zero _ hq) (by positivity) (by exact_mod_cast hk) ?_
    (Nat.cast_le.mpr (row_step h.1 hf ht j))
  rw [sub_le_iff_le_add]
  exact_mod_cast row_overlap h n j

end Fibres

end ComplexGap

end Directions.Critical
