/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.AtlasClosure
public import Atlas31.Models.AtlasSpecs
public import Atlas31.Rational.RatMixEnd
public import Atlas31.Exceptional.ExtraMixEnd
public import Atlas31.Repeated.SmallListed
public import Critical31.Jamison

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

/-! Exhausting all symmetric exceptions with a repeated occupied ray.
The missing orientation is handled by starting at a last repeated ray
before a singleton. No bound on the radii is assumed in advance. -/

variable {P Q : Finset ℂ} {A B : List Spec}

theorem Listed.pull (F : PlaneMap) (h : Listed A (P.image F)) : Listed A P := by
  obtain ⟨q,hq,G,hG⟩ := h
  exact ⟨q,hq,F.trans G,by rw [image_image] at hG;exact hG⟩

theorem Listed.include_in (h : Listed A P) (hs : ∀ q ∈ A, q ∈ B) : Listed B P := by
  obtain ⟨q,hq,G,hG⟩ := h
  exact ⟨q,hs q hq,G,hG⟩

theorem Listed.to_catalogue (h : Listed specs P) :
    ∃ Q ∈ catalogue, ∃ F : PlaneMap, P.image F = Q := by
  obtain ⟨q,hq,G,hG⟩ := h
  exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,G,hG⟩

end Atlas

open Atlas

namespace IndexedSpokes

variable (C : IndexedSpokes)

theorem mixed_board {l : ℤ} (hs : 3 ≤ C.s) (ht : C.T=1) (hn : ¬C.FourSingles)
    (hw : C.weight ≤ 24) (ho : ¬C.ParallelRow l)
    (hd : 1 < C.d l) (hu : C.d (l+1)=1) :
    Listed (rational ++ extras) (shape (C.board l) (C.chartPt l)) := by
  have H := C.board_complete l ht hn hw hs ho
  have h₀ : n (C.board l) 0 = C.d l := rfl
  have h₁ := (C.board_span l).single_next hu
  have hk := C.board_short mixedSymbolic mixedGraph ht hn hs hu ho
  by_cases hq : (C.chartPt l 0 1).re=2 ∨ (C.chartPt l 0 1).re=3
  · by_cases h : C.d l ≤ 3
    · exact (rational_mixed H (by omega) (by omega) h₁ hq).include_in
        (fun _ hm => List.mem_append_left _ hm)
    by_cases h' : C.d l+3 ≤ C.weight
    · exact (ho (C.long_row mixedGraph ht hn (by omega) hu hq h')).elim
    have hl := C.exterior_min l hs
    exact (rational_two_exterior H (by omega) (by omega) h₁ hq
      (by rw [C.board_sum];omega)).elim
  exact (H.exceptional (by omega) (by omega) h₁ (fun h => hq (Or.inl h))
    (fun h => hq (Or.inr h))).include_in (fun _ hm => List.mem_append_right _ hm)

end IndexedSpokes

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P)

theorem no_four_singles (h : Critical P) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hf : ¬FourFamilies P) : ¬C.indexed.FourSingles := by
  rintro ⟨i,ha,hb,hc,hd,h₁,h₂⟩
  exact hf (Or.inl (Or.inr (Or.inr (C.four_points h ht hs i ha hb hc hd h₁ h₂))))

theorem mixed_listed (h : Critical P) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hf : ¬FourFamilies P)
    (hd : ∃ i : ℤ, 1 < C.indexed.d i) (hu : ∃ i : ℤ, C.indexed.d i=1) :
    Listed (rational ++ extras) P := by
  obtain ⟨l,hi,hj⟩ := C.indexed.mixed_start hd hu
  have hw : C.indexed.weight ≤ 24 := by
    by_contra! hz
    exact hf ((jamison (by rw [C.total];omega)).mp h)
  have ho : ¬C.indexed.ParallelRow l :=
    fun g => hf (Or.inl (Or.inr (Or.inr (C.tricolumnar_of_row hs ht g))))
  obtain ⟨F,he⟩ := C.board_image l ht
  apply Listed.pull F
  rw [he]
  exact C.indexed.mixed_board hs ht (C.no_four_singles h hs ht hf) hw ho hi hj

theorem multiple_listed (h : Critical P) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hf : ¬FourFamilies P) (hd : ∃ i : ℤ, 1 < C.indexed.d i) : Listed specs P := by
  by_cases hu : ∃ i : ℤ, C.indexed.d i=1
  · apply (C.mixed_listed h hs ht hf hd hu).include_in
    exact fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)
  have hm (i : ℤ) : 1 < C.indexed.d i :=
    lt_of_le_of_ne (C.indexed.d_pos i) (fun he => hu ⟨i,he.symm⟩)
  exact (C.repeated_listed hs ht hm).include_in fun _ hx => List.mem_append_right _ hx

end ScaledFan

end Directions.Critical
