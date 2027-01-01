/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCFreeAxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Sum the triangular overlap bound over all independent rows. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

open Fibres Real

variable {A : Finset ℂ} {e p : ℕ} {b : ℂ}

theorem transported_end {t : ℂ} (h : Step A p t) (hq : q≠0) (b : ℂ) (j : ℕ) :
    (ends (Fibres.row A (fun x => q*x+b) j) (q^j*t)).card ≤ p := by
  let f : ℂ → ℂ := fun x => q*x+b
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel₀ hq (add_right_cancel h)
  have hh (j : ℕ) (x : ℂ) : f^[j] (x+t)=f^[j] x+q^j*t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',pow_succ']
      unfold f
      ring
  rw [Fibres.row,translate_image A t (q^j*t) (hi.iterate j) (hh j)]
  exact h.2

theorem stack_bound (ht : Transcendental ℚ q) (hv : LinearIndependent ℚ⟮q⟯ v)
    (h : Near A e (fun x => q*x+b)) (hs : ∀ i, Step A p (v i)) (hp : 0<p)
    (hk : p≤A.card) (n : ℕ) :
    let k := (A.card:ℝ)
    let L := log (k/p)
    d*((2*(n:ℝ)+1)*k*L - (n:ℝ)*(n+1)*e*(L+1)) ≤ k * log k := by
  let f := fun x => q*x+b
  let w := doubleAxis q v (2*n+1)
  let W := fun j => (A.card:ℝ)*log ((A.card:ℝ)/p) -
      (distance n j:ℝ)*e*(log ((A.card:ℝ)/p)+1)
  have hw := free_axes ht hv (2*n+1)
  have hu (ij : Fin d × Fin (2*n+1)) :
      W ij.2 ≤ entropy (Fibres.row A f n) (Dimension.flat w {ij}) := by
    refine Fibres.lower (B:=Fibres.row A f ij.2) (Dimension.mem_flat w ij) (hw.ne_zero ij)
      (by positivity) (by exact_mod_cast hk) ?_
      (Nat.cast_le.mpr (transported_end (hs ij.1) ht.ne_zero b _))
    rw [sub_le_iff_le_add]
    exact_mod_cast row_overlap h n ij.2
  have hh := (sum_le_sum (s:=univ) fun i _ => hu i).trans (Dimension.flag hw _ _)
  have hm : (Fibres.row A f n).card = A.card := card_image_of_injective _ (h.1.iterate n)
  rw [hm,Fintype.sum_prod_type] at hh
  dsimp only at hh
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range W] at hh
  unfold W at hh
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,←sum_mul,distance_sum] at hh
  push_cast at hh
  dsimp only
  convert hh using 1
  ring

end LocalSize

end ComplexGap

end Directions.Critical
