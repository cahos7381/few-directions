/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowAsymForward

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

open ShortAsym Complex
variable {P : Finset ℂ} (C : ScaledFan P)

theorem pentagram_model (ht : 1<C.T) (hs : C.s=5) (hd : ∀ j, C.indexed.d j = 1) :
    AsymmetricModels P := by
  obtain ⟨i,hi⟩ := C.any_start ht
  let a := C.T-1
  have ha : 0<a := sub_pos.mpr ht
  have hq : a^2=a+1 := C.indexed.pentagon_parameters hs ht hd
  have hh : a*a=a+1 := by rwa [←sq]
  have hag : a=g := golden_eq ha hq
  have hg : 1<a := hag.symm ▸ g_pos
  have ht' : a+1=C.T := sub_add_cancel _ _
  have hz : C.p (i+2) = a • C.p (i+1) - C.p i := C.indexed.asymmetric_five hs ht hd i
  have hw : C.p (i+3) = a • (C.p (i+1)-C.p i) := by
    have hh' : C.p (i+1+2) = a • C.p (i+1+1) - C.p (i+1) :=
      C.indexed.asymmetric_five hs ht hd (i+1)
    rw [show i+1+2=i+3 by omega,show i+1+1=i+2 by omega,hz,smul_sub,smul_smul,hh,
      add_smul,one_smul] at hh'
    rw [hh',smul_sub]
    abel
  have hv : C.p (i+4) = C.p (i+1) - a • C.p i := by
    have hh' : C.p (i+2+2) = a • C.p (i+2+1) - C.p (i+2) :=
      C.indexed.asymmetric_five hs ht hd (i+2)
    rw [show i+2+2=i+4 by omega,show i+2+1=i+3 by omega,hw,hz,smul_smul,hh,
      add_smul,one_smul,smul_sub] at hh'
    rw [hh']
    abel
  have hm := pentagram_listed ha hq
  have hc := pentagram_card hg
  rw [pentagram,ht'] at hm hc
  obtain ⟨L,hx,hy⟩ := C.chart i
  refine C.arms_listed L hm (by rw [C.single_card hd,hs,hc]) ?_
  intro z hmem
  simp only [pent,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl
  · rw [hx];exact C.first_reaches hi
  · rw [map_neg,hy];exact C.next_reaches hi
  · rw [map_sub,map_smul,hy,hx,←hz];exact C.third_reaches hi
  · rw [map_smul,map_sub,hx,hy,←neg_sub (C.p (i+1)),smul_neg,←hw]
    simpa only [one_smul] using C.odd_reaches hi (by rw [Int.odd_iff];omega) (C.A_one (i+3))
  rw [map_sub,map_smul,hy,hx,←hv]
  simpa only [one_smul] using C.even_reaches hi (by rw [Int.even_iff];omega) (C.A_one (i+4))

/-- A nontrivial alternating factor leaves only seven affine models. -/
theorem asymmetric_models (ht : 1<C.T) : AsymmetricModels P := by
  obtain ⟨k,hk⟩ := C.odd ht
  have h₂ := C.two
  have hs : 3 ≤ C.s := by omega
  by_cases hd : ∃ i, 1 < C.indexed.d i
  · by_cases hu : ∃ i, C.indexed.d i = 1
    · exact C.spike_model ht hs hd hu
    exact C.tripod_model ht hs (fun i => by
      have hn : C.indexed.d i ≠ 1 := fun he => hu ⟨i,he⟩
      have := C.indexed.d_pos i
      omega)
  push Not at hd
  have hu (i : ℤ) : C.indexed.d i = 1 := le_antisymm (hd i) (C.indexed.d_pos i)
  by_cases hi : 6 ≤ C.s
  · exact (ht.ne' (C.indexed.symmetric_of_single hi hu)).elim
  rcases show C.s=3 ∨ C.s=5 by omega with he|he
  · exact C.triangle_model ht he hu
  exact C.pentagram_model ht he hu

end ScaledFan

end Directions.Critical
