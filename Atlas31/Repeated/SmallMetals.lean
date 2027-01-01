/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallCycle
public import Atlas31.Repeated.SmallGolden
public import Atlas31.Repeated.SmallSilver

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem golden_penta (hs : 4 ≤ C.s) (he : q^2=q+1) : C.PentaForm q := by
  have hp := L.golden_step hs he
  refine ⟨?_,?_,hp⟩
  · have h₂ : C.p 2 = -C.p 0 + q • C.p 1 := by simpa using hp 0
    have h₃ : C.p 3 = -C.p 1 + q • C.p 2 := by simpa using hp 1
    have h₄ : C.p 4 = -C.p 2 + q • C.p 3 := by simpa using hp 2
    have hu := L.at_most_five
    by_contra! hn
    have h : det (C.p 0) (C.p 4) = 0 := by
      rw [show (4:ℤ)=0+C.s by omega,C.turn,det_neg_right,det_self,neg_zero]
    rw [h₄,h₃,h₂] at h
    simp only [det_add_right,det_neg_right,det_smul_right,det_self] at h
    have hz : det (C.p 0) (C.p 1) = 0 := by
      linear_combination h - (q+1) * det (C.p 0) (C.p 1) * he
    exact (C.adj_pos 0).ne' hz
  intro i
  have hh : C.d i ≤ 3 := (L.layer i).equal_card L.symm (L.golden_equal hs he i)
  exact Nat.le_antisymm hh (L.golden_many hs he i)

theorem silver_quad (hs : 4 ≤ C.s) (he : q^2=2*q+1) : C.QuadForm (q-1) (q-1) := by
  have hp := L.silver_step hs he
  refine ⟨?_,L.silver_double he,0,by simpa using hp 0,by simpa using hp 1⟩
  by_contra! hn
  have h₂ : C.p 2 = -C.p 0 + (q-1) • C.p 1 := by simpa using hp 0
  have h₃ : C.p 3 = -C.p 1 + (q-1) • C.p 2 := by simpa using hp 1
  have h₄ : C.p 4 = -C.p 2 + (q-1) • C.p 3 := by simpa using hp 2
  have hh := C.order 0 4 (by omega) (by omega)
  rw [h₄,h₃,h₂] at hh
  simp only [det_add_right,det_neg_right,det_smul_right,det_self] at hh
  have hz : ((q-1)^3-2*(q-1)) * det (C.p 0) (C.p 1) = 0 := by
    linear_combination (q-1)*det (C.p 0) (C.p 1)*he
  linarith

theorem silver_triple (hs : C.s=3) (he : q^2=2*q+1) : C.TripleForm 2 2 1 (q-1) := by
  obtain ⟨h₂,h₃⟩ := L.silver_range he
  have hr (i : ℤ) : L.r i = 1 ∨ L.r i = q-1 ∨ L.r i = (q-1)/2 := by
    rcases L.silver_shape he i with h|h|h|h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    exact Or.inr (Or.inr h.1)
  have h₀ : ∃ i : ℤ, L.r i = 1 := by
    by_contra! hn
    have hh : ∀ i : ℤ, L.r i = q-1 ∨ L.r i = (q-1)/2 :=
      fun i => (hr i).resolve_left (hn i)
    have hc := L.triple_cycle hs 0
    have hq : (q-1)^3=2*(q-1) := by linear_combination (q-1)*he
    rcases hh 0 with hu|hu <;> rcases hh (0+1) with hv|hv <;>
      rcases hh (0+2) with hw|hw <;> rw [hu,hv,hw] at hc <;> linarith
  obtain ⟨i,hi⟩ := h₀
  have ht : L.t i = q-1 := by
    have h := (L.triple_rel hs (i-1)).1
    rw [sub_add_cancel] at h
    rcases L.silver_shape he i with ⟨_,hk⟩|⟨_,hk⟩|⟨hj,_⟩|⟨hj,_⟩
    · rw [hk] at h
      rcases hr (i-1) with hu|hu|hu <;> rw [hu] at h <;> linarith
    · exact hk
    · linarith
    linarith
  have hd := L.silver_double he
  exact L.triple_intro hs i (hd _) (hd _) (hd _) hi ht

end IndexedSpokes.SmallRate

end Directions.Critical
