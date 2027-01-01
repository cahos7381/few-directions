/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniPair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b r u : ℝ}

theorem Rec.three (h : C.Rec i a r) (g : C.Rec (i+1) b u) (hs : C.s=3) :
    b*r = 1 ∧ u = b*a := by
  have e := g.step
  rw [show i+3=i+(C.s:ℤ) by omega,C.turn] at e
  constructor
  · apply mul_right_cancel₀ (C.adj_pos i).ne'
    have he := congrArg (det (C.p (i+1))) e
    rw [det_neg_right,det_swap (C.p i),det_sub_right,det_smul_right,h.det_step,
      det_smul_right,det_self] at he
    linarith
  apply mul_right_cancel₀ (C.adj_pos i).ne'
  have he := congrArg (det (C.p i)) e
  rw [det_neg_right,det_self,det_sub_right,det_smul_right,h,det_sub_right,det_smul_right,
      det_smul_right,det_self,det_smul_right] at he
  linarith

theorem three_single (C : IndexedSpokes) (hs : C.s = 3) (ht : C.T=1)
    (hd : ∀ i, C.d i=1) :
    (∀ i : ℤ, C.p (i+2) = (1:ℝ) • C.p (i+1) - C.p i) ∨
    (∃ i, C.Rec i 2 1) := by
  by_cases ha : C.AllA
  · left
    intro i
    obtain ⟨a,_,h⟩ := ha i
    obtain ⟨b,_,g⟩ := ha (i+1)
    obtain ⟨he,hg⟩ := h.three g hs
    have he' : b=1 := by linarith
    rw [he',one_mul] at hg
    rw [h,←hg,one_smul ℝ (C.p i)]
  obtain ⟨i,d,hd₀,hd₁,h⟩ := C.has_b_if_not_all_a hs.ge ht hd ha
  right
  refine ⟨i+1,?_⟩
  rcases C.short_letter_symm hs.ge ht hd (i+1) with ⟨b,_,g⟩|⟨u,hu,_,g⟩|⟨u,hu,g⟩
  · obtain ⟨he,hg⟩ := h.three g hs
    rwa [show (2:ℝ)=b by linarith]
  · obtain ⟨he,hg⟩ := h.three g hs
    exfalso
    linarith
  obtain ⟨he,hg⟩ := h.three g hs
  exfalso
  linarith

end IndexedSpokes

end Directions.Critical
