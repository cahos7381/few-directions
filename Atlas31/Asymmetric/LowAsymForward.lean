/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowChart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

open ShortAsym Complex
variable {P : Finset ℂ} (C : ScaledFan P) {i : ℤ}

theorem triangle_model (ht : 1<C.T) (hs : C.s=3) (hd : ∀ j, C.indexed.d j = 1) :
    AsymmetricModels P := by
  obtain ⟨i,hi,hf⟩ := C.at_start ht C.indexed.Flat (fun _ => C.indexed.short_turn)
    (C.indexed.short_flat (show 3 ≤ C.indexed.s from hs.ge) ht hd)
  have hh := C.indexed.triangle_parameters hs ht hd hf
  have he : C.p (i+2) = (C.T-1) • C.p (i+1) - C.p i := by
    rwa [IndexedSpokes.Flat,IndexedSpokes.Rec,one_smul] at hf
  obtain ⟨L,hx,hy⟩ := C.chart i
  refine C.arms_listed (S:=tri C.T) L (triangle_listed ht hh) ?_ ?_
  · rw [C.single_card hd,hs,(show (arms C.T (tri C.T)).card=7 from triangle_card ht)]
  intro z hz
  simp only [tri,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · rw [hx];exact C.first_reaches hi
  · rw [map_neg,hy];exact C.next_reaches hi
  rw [map_sub,map_smul,hy,hx,←he]
  exact C.third_reaches hi

theorem spike_model (ht : 1<C.T) (hs : 3 ≤ C.s) (hd : ∃ j, 1 < C.indexed.d j)
    (hu : ∃ j, C.indexed.d j=1) : AsymmetricModels P := by
  have hperiod (j : ℤ) (h : 1 < C.indexed.d j ∧ C.indexed.d (j+1)=1) :
      1 < C.indexed.d (j+C.s) ∧ C.indexed.d (j+C.s+1)=1 := by
    rw [show j+C.s+1=j+1+C.s by omega]
    change 1 < C.indexed.d (j+C.indexed.s) ∧ C.indexed.d (j+1+C.indexed.s)=1
    rwa [C.indexed.d_period,C.indexed.d_period]
  obtain ⟨i,hi,hi₀,hi₁⟩ := C.at_start ht _ hperiod (C.indexed.mixed_start hd hu)
  obtain ⟨hs',h₀,h₂,hT,hv,he⟩ := C.indexed.spike_shape hs ht hi₀ hi₁
  change C.p (i+2) = C.p (i+1)-C.T • C.p i at he
  obtain ⟨L,hx,hy⟩ := C.chart i
  refine C.arms_listed (S:=thorn C.T) L (spike_listed ht hT) ?_ ?_
  · rw [C.three_card hs' i,h₀,hi₁,h₂,(show (arms C.T (thorn C.T)).card=9 from spike_card ht)]
  intro z hz
  simp only [thorn,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · rw [hx];exact C.first_reaches hi
  · rw [map_neg,hy];exact C.next_reaches hi
  · rw [map_sub,map_smul,hy,hx,←he];exact C.third_reaches hi
  rw [map_smul,hx]
  exact C.even_reaches hi (by rw [Int.even_iff];omega) hv

theorem tripod_model (ht : 1<C.T) (hs : 3 ≤ C.s) (hd : ∀ j, 1 < C.indexed.d j) :
    AsymmetricModels P := by
  obtain ⟨i,hi⟩ := C.any_start ht
  obtain ⟨q,hq,hs',hh,hv,he⟩ := C.indexed.double_shape hs ht hd
  change Tripod.Valid q C.T at hq
  have hz : C.p (i+2)=C.p (i+1)-C.p i := he _
  obtain ⟨L,hx,hy⟩ := C.chart i
  have ha (x : ℂ) (h : x ∈ Tripod.axes) :
      C.Reaches (L x) ∧ C.Reaches (q • L x) := by
    rcases Tripod.axes_cases h with rfl|rfl|rfl
    · rw [hx]
      exact ⟨C.first_reaches hi,C.even_reaches hi (by rw [Int.even_iff];omega) (hv _)⟩
    · rw [map_neg,hy]
      exact ⟨C.next_reaches hi,C.odd_reaches hi (by rw [Int.odd_iff];omega) (hv _)⟩
    rw [map_sub,hy,hx,←hz]
    exact ⟨C.third_reaches hi,C.even_reaches hi (by rw [Int.even_iff];omega) (hv _)⟩
  apply in_list L hq.listed
  · rw [C.three_card hs' i,hh,hh,hh,hq.card]
  intro z h
  rcases Tripod.mem_shape.mp h with rfl|⟨x,hx',a,ha',rfl⟩
  · rw [map_zero];exact C.bal.mem
  rw [map_smul]
  rcases Tripod.mem_coeffs.mp ha' with he'|he'|he'|he' <;> rw [he']
  · rw [one_smul];exact (ha x hx').1.1
  · exact (ha x hx').2.1
  · exact (ha x hx').1.2
  rw [←neg_mul,mul_smul]
  exact (ha x hx').2.2

end ScaledFan

end Directions.Critical
