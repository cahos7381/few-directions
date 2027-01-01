/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MixedWindow

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : Bool} {i a j b : ℕ}
variable (H : MixedWindow m w f)
include H

theorem hit_label {z : ℂ} (h : MixedHit m w i j b z) (hj : j < m.length) :
    ∃ v ∈ mixedLabels m w, v ≠ 0 ∧ det z v = 0 := by
  obtain ⟨k,hi,hk,hs⟩ := h
  rcases hs with ⟨h₁,he⟩|⟨c,d,hc,hd,_,he⟩
  · have h₀ : 0 < k := by omega
    have hl : k < m.length := by omega
    refine ⟨w k 0,?_,?_,he⟩
    · refine List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩
      rw [show k-1+1=k by omega]
      exact List.mem_cons_self
    · intro hne
      have hh := H.height k 0 h₀ hl (H.pos k hl)
      rw [hne,Complex.zero_im] at hh
      exact lt_irrefl _ hh
  refine ⟨w k c + w (k+1) d,?_,?_,he⟩
  · exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
        List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩⟩)⟩
  intro he'
  have ht := H.order k c (k+1) d (by omega) (by omega) hc hd
  have hh := congrArg (det (w k c)) he'
  rw [det_add_right,det_self,zero_add] at hh
  simp only [det,Complex.zero_re,Complex.zero_im,mul_zero,sub_zero] at hh ht
  exact ht.ne' hh

theorem sum_label (i a j b : ℕ) (hij : i < j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j) :
    ∃ v ∈ mixedLabels m w, v ≠ 0 ∧ det (w i a+w j b) v=0 :=
  H.hit_label (H.sums _ _ _ _ hij hj ha hb) hj

theorem diff_label (i a j b : ℕ) (hij : i < j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j) (he : mixedInterior m w f (w i a - w j b)) :
    ∃ v ∈ mixedLabels m w, v ≠ 0 ∧ det (w i a-w j b) v=0 :=
  H.hit_label (H.diffs _ _ _ _ hij hj ha hb he) (by omega)

theorem diff_diagonal (i a b : ℕ) (hi : i+1 < m.length)
    (ha : a < n m i) (hb : b < n m (i+1)) (ha' : 0 < a) (hb' : 0 < b) :
    ∃ c d, c < n m i ∧ d < b ∧
      det (w i a + w (i+1) b) (w i c + w (i+1) d) = 0 := by
  have he := H.diagonal i (a-1) (b-1) hi (by omega) (by omega)
  rw [show a-1+1=a by omega, show b-1+1=b by omega] at he
  exact ⟨a-1,b-1,by omega,by omega,he⟩

end MixedWindow

end Directions.Critical
