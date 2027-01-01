/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.AtlasClosed
public import Atlas31.Repeated.SmallList

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

/-- The all-multiple representatives in the shared quadratic vector format. -/
def repeated : List Spec := [
   (1,[
      [⟨1,0,0,0,1⟩,⟨2,0,0,0,1⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,2,0,1⟩],
      [⟨-1,0,1,0,1⟩,⟨-2,0,2,0,1⟩]]),
   (1,[
      [⟨1,0,0,0,1⟩,⟨2,0,0,0,1⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,2,0,1⟩],
      [⟨-1,0,1,0,1⟩,⟨-2,0,2,0,1⟩],
      [⟨-2,0,1,0,1⟩,⟨-4,0,2,0,1⟩]]),
   (2,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,1⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,1⟩],
      [⟨-1,0,0,1,1⟩,⟨-1,-1,2,1,1⟩]]),
   (2,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,1⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,1⟩],
      [⟨-1,0,0,1,1⟩,⟨-1,-1,2,1,1⟩],
      [⟨0,-1,1,0,1⟩,⟨-2,-1,1,1,1⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩],
      [⟨-1,0,1,0,1⟩,⟨-1,-1,1,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩,⟨3,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩],
      [⟨-1,0,1,0,1⟩,⟨-1,-1,1,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩,⟨0,0,3,1,2⟩],
      [⟨-1,0,1,0,1⟩,⟨-1,-1,1,1,2⟩,⟨-3,-1,3,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩,⟨3,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩,⟨0,0,3,1,2⟩],
      [⟨-1,0,1,0,1⟩,⟨-1,-1,1,1,2⟩,⟨-3,-1,3,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩,⟨3,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩],
      [⟨-1,-1,2,0,2⟩,⟨-3,-1,1,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩,⟨3,1,0,0,2⟩,⟨2,1,0,0,1⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩],
      [⟨-1,-1,2,0,2⟩,⟨-3,-1,1,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩,⟨0,0,3,1,2⟩],
      [⟨1,-1,2,0,2⟩,⟨-2,0,1,1,2⟩,⟨-1,-1,3,1,2⟩]]),
   (5,[
      [⟨1,0,0,0,1⟩,⟨1,1,0,0,2⟩,⟨3,1,0,0,2⟩],
      [⟨0,0,1,0,1⟩,⟨0,0,1,1,2⟩,⟨0,0,3,1,2⟩],
      [⟨-2,0,1,1,2⟩,⟨-1,-1,3,1,2⟩,⟨-3,-1,4,2,2⟩],
      [⟨-1,-1,1,1,2⟩,⟨-3,-1,3,1,2⟩,⟨-2,-1,2,1,1⟩],
      [⟨-1,-1,2,0,2⟩,⟨-3,-1,1,1,2⟩,⟨-4,-2,3,1,2⟩]])]

theorem repeated_length : repeated.length = 12 := rfl

theorem gold_inverse : fanGold⁻¹ = fanGold-1 := by
  have hp : 0 < fanGold := by unfold fanGold;positivity
  rw [inv_eq_one_div,div_eq_iff hp.ne',fanGold]
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
set_option linter.unusedSimpArgs false in
theorem repeated_eq :
    repeated.map (fun e => e.2.map (List.map (V.eval e.1))) = twelve := by
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₅ : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₃ : Real.sqrt 5 ^ 3 = 5*Real.sqrt 5 := by rw [pow_succ,h₅]
  simp only [repeated,twelve,threeRows,fourRows,fiveRows,powerRow,show List.range 2=[0,1] by rfl,
    show List.range 3=[0,1,2] by rfl,show List.range 4=[0,1,2,3] by rfl,
    List.map_cons,List.map_nil,List.cons.injEq,and_true,V.eval,Complex.ext_iff,
    Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    smul_eq_mul,gold_inverse]
  norm_num [fanGold,fanSilver]
  ring_nf
  norm_num [h₂,h₅,h₃]
  ring_nf
  simp

end Atlas

end Directions.Critical
