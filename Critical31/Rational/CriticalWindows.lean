/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalWindowLines

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Real singleton windows with normalized starting vectors and an exact extension rule. -/

namespace IndexedSpokes

open Complex
variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {i j k m : ℕ} {x y z u v : ℂ} {a b r : ℝ}

namespace SingleContext

variable (H : C.SingleContext)
include H

theorem window_lead (l : ℤ) (m : ℕ) (aa : Bool) (hl : 4 ≤ m) (hm : m < 9)
    (ha : aa = true → C.AllA) :
    ∃ u ∈ leadLines (C.window l) m aa, u ≠ 0 ∧
      det (C.window l (m-2)+C.window l m) u = 0 := by
  cases aa with
  | false =>
    exact available_line (H.window_order l) (by omega) hm (H.window_sums l _ _ (by omega) hm)
  | true =>
    refine ⟨C.window l (m-1),by simp [leadLines],?_,?_⟩
    · intro he
      have hu := H.window_height l (m-1) (by omega) (by omega)
      simp [he] at hu
    obtain ⟨a,_,he⟩ := ha rfl (l+((m-2:ℕ):ℤ))
    have hr := (C.window_rec l (m-2) a 1).mp he
    rw [show m-2+2=m by omega,show m-2+1=m-1 by omega,one_smul] at hr
    have h' : C.window l (m-2)+C.window l m = a • C.window l (m-1) := by
      rw [hr,add_sub_cancel]
    rw [h',det_smul_left,det_self,mul_zero]

theorem window_extend (l : ℤ) (m : ℕ) (aa : Bool) (hl : 4 ≤ m) (hm : m < 9)
    (ha : aa = true → C.AllA)
    (ht : Directions.turn (C.window l 0) (C.window l 1) (C.window l 2) ≠ 0) :
    ∃ j : ℕ, j < 3 ∧ j ≠ m-2 ∧
    ∃ u ∈ leadLines (C.window l) m aa, ∃ v ∈ linesTo (C.window l) j m, det u v ≠ 0 ∧
      C.window l m =
        (det (C.window l (m-2) - C.window l j) v / det u v) • u - C.window l (m-2) := by
  obtain ⟨u,hu,hnu,hx⟩ := H.window_lead l m aa hl hm ha
  obtain ⟨j,hj,hnj,hne⟩ := nonparallel_source _ _ hnu hx ht
  obtain ⟨v,hv,hnv,hy⟩ := available_line (H.window_order l) (show j < m-1 by omega) hm
    (H.window_sums l j m (by omega) hm)
  have huv : det u v ≠ 0 := by
    intro hh
    exact hne (det_line_zero hnv (by rw [det_swap,hh,neg_zero]) (by rw [det_swap,hy,neg_zero]))
  exact ⟨j,hj,hnj,u,hu,v,hv,huv,line_intersection hx hy huv⟩

theorem windows : C.WindowExistence := by
  intro l
  exact ⟨C.window l,C.window_first _,C.window_second _,C.window_rec _,H.window_order _,
    H.window_height _,fun i _ => H.window_no_four l i,H.window_sums _,H.window_diffs _,
    H.window_extend _⟩

end SingleContext

end IndexedSpokes

end Directions.Critical
