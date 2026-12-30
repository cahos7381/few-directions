module

public import Addenda.Angles.AngleFlatRelabel

/-!
# Each minimal geometric generator comes from a mobile marked cell
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
open Turn.SmallOrders
variable {κ : Type} {c : κ} {y : κ → ℝ} {e : ι ≃ κ}
open Turn Turn.Ranging Turn.Frequency
variable {R : Finset ℂ → Prop}

theorem contributing (hr : stable R) (hn : 5≤n)
    (hd : d∈basic n (orders n R)) :
    ∃ A : Finset ℂ,∃ ho : 1∈A, A.card=n ∧ mobile (anchor ho) (angles A) ∧
      period (anchor ho) (angles A)=d ∧
      AngleSieve.spectrum (anchor ho) (angles A)⊆orders n R := by
  have ht := basic_test hd
  have hh : d*probe n∈orders n R := (mem_filter.mp ht).2
  have hl := (tiny_lt (by omega : 0<n)).trans_le (probe_large (test_bounds ht).1)
  obtain ⟨P,hP,he,hx,hp,hM⟩ := hh
  obtain ⟨A,ho,hc,ha,hs⟩ := cell_orders hr hp he hx (by omega) hM
  have hf := Ranging.normal ho
  have hw : Fintype.card A=n := (Fintype.card_coe A).trans (hc.trans hP)
  have hm := mobile_of_large hf ha (by rwa [hw])
  rw [hP] at hs
  refine ⟨A,ho,hc.trans hP,hm,?_,hs⟩
  have hv : period (anchor ho) (angles A)≤tinyCost n := (period_le hf).trans (by rw [hw])
  apply (mem_filter.mp hd).2
  · exact (mem_tests (class_pattern hr hn) (by omega)).mpr
      ⟨period_pos ..,hv,fun M hM hd' => hs ((large hf hm (by rwa [hw])).mpr hd')⟩
  exact (probe_dvd (period_pos ..) hv).mp (spectrum_dvd ha)

theorem half_basic (hr : stable R) (hn : 5≤n) (hd : d∈basic n (orders n R)) :
    2*d ≤ tinyCost n := by
  obtain ⟨A,ho,hc,hm,he,_⟩ := contributing hr hn hd
  have h := half_period (Ranging.normal ho) hm
  rwa [Fintype.card_coe,hc,he] at h

theorem half_cycle (hr : stable R) (hn : 5≤n) :
    cycleSize n (orders n R) ∣ (Icc 1 (2^(n-2))).lcm id := by
  apply Finset.lcm_dvd
  intro e he
  have hb := half_basic hr hn he
  rw [tinyCost,show n-1=n-2+1 by omega,pow_succ] at hb
  apply Finset.dvd_lcm (f:=id)
  exact mem_Icc.mpr ⟨(test_bounds (basic_test he)).1,by omega⟩

theorem ready_large (hn : 5≤n) (hN : ready n N) : tinyCost n<N := by
  have ht : tinyCost n<ceilingSize n := by
    have hp : 0<tinyCost n := by unfold tinyCost;positivity
    exact (lt_mul_iff_one_lt_left hp).mpr (by omega)
  exact ht.trans_le ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hN))

theorem stronger (hr : stable R) (hn : 5≤n) (hN : ready n N) :
    N∈orders n R ↔ ∃ d∈basic n (orders n R),d∣N := by
  constructor
  · intro h
    obtain ⟨d,hd,hl,hv,hf⟩ := class_pattern hr hn N h (ready_large hn hN)
    obtain ⟨e,he,hw⟩ := basic_dvd ((mem_tests (class_pattern hr hn) (by omega)).mpr ⟨hd,hl,hf⟩)
    exact ⟨e,he,dvd_trans hw hv⟩
  rintro ⟨d,hd,hv⟩
  obtain ⟨A,ho,hc,hm,he,hs⟩ := contributing hr hn hd
  exact hs ((after_ready (Ranging.normal ho) hm (by rwa [Fintype.card_coe,hc])).mpr (by rwa [he]))

theorem new_tail (hr : stable R) (hn : 5≤n) (hN : threshold n≤N) :
    N∈orders n R ↔ ∃ d∈basic n (orders n R),d∣N :=
  stronger hr hn (ready_of_large (by omega) hN)

end AngleFlat

end Directions
