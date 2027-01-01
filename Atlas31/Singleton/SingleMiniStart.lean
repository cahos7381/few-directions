/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniClosed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}

def MiniConclusion (C : IndexedSpokes) : Prop :=
  ∃ l : ℤ, Atlas.Listed Atlas.singles (miniShape C.s (C.window l))

namespace MiniContext

variable (H : C.MiniContext) (M : MiniStarts)
include H M

theorem by_descending (ha : ¬C.AllA) : C.MiniConclusion := by
  obtain ⟨i,d,hd,hu,hb⟩ :=
    C.has_b_if_not_all_a (by have := H.low;omega) H.symm H.single ha
  let k := d⁻¹
  have hk : 1 < k := (one_lt_inv₀ hd).mpr hu
  obtain ⟨c,_,h⟩ := H.b_next (i:=i) hk (by rw [one_div,show k=d⁻¹ from rfl,inv_inv];exact hb)
  have hp := sub_pos.mpr hk
  have hk' : 1+(k-1)=k := by ring
  obtain ⟨hs,hv⟩ := H.b_pair hk h.1 h.2
  refine ⟨i,?_⟩
  rcases hv with he|he|he|he|he
  · have h₂ : c = 2 := by apply mul_left_cancel₀ (zero_lt_one.trans hk).ne';linarith
    exact M.row0 (H.mini i) hp (by rw [hk',←h₂];exact h)
  · exact M.row1 (H.mini i) hp (by rw [hk'];rwa [he] at h)
  · have h₂ : c = 2*(k-1) := by linarith
    exact M.row2 (H.mini i) hp (by rw [hk',←h₂];exact h)
  · have h₂ : k = 2 := by linarith
    have hc : 0 < c-2 := by rw [h₂] at hs;linarith
    exact M.row3 (H.mini i) hc (by rw [add_sub_cancel,←h₂];exact h)
  have h₂ : c = 2/(k-1) := by rw [eq_div_iff hp.ne'];linarith
  exact M.row4 (H.mini i) hp (by rw [hk',←h₂];exact h)

theorem by_large_unit (ha : C.AllA) (h : C.AA i a 1) (hg : 2<a) : C.MiniConclusion := by
  exact ⟨i,M.row5 (H.mini i) (sub_pos.mpr hg) ha (by rw [add_sub_cancel];exact h)⟩

end MiniContext

end IndexedSpokes

end Directions.Critical
