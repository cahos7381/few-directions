module

public import Addenda.Asymptotics.BadTransfer

/-!
# Tangent specializations and the finite-to-continuum transition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal Trace Trace.Spectrum Trace.Tangencies
open scoped Classical

variable {n h d m : ℕ} {u : ℂ}

/-- Every value having continuum many classes at 2n−3 directions has a convex
    realization at 2n−4 directions. -/
theorem direction_six_transfer (hn : 55002 ≤ n) (hc : Cardinal.mk (Spectrum.classes n 3 m) = 𝔠) :
    ∃ P, innerPoints P = ∅ ∧ affineClass P ∈ Spectrum.classes n 4 m := by
  obtain ⟨hv,_⟩ := (direction_six_infinite hn (by decide)).1.mp hc
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  have ht := draw (by omega) he ((direction_six_variants hn hv).1.mp hc)
  rwa [Nat.sub_add_cancel (by omega)] at ht

/-- Exact number of retained classes on a prescribed non-polygon axis. -/
theorem direction_six_tangents (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h) :
    (family h u : Set (Set (Finset ℂ))) ⊆
        Spectrum.classes (h+2) 4 (floorCount h + extra (roots h) (code u)) ∧
    2*(family h u).card + (blocked h (code u)).card = h :=
  ⟨included hh hv hu hp,cardinal (by omega) hv hu hp⟩

/-- Above the baseline the obstruction costs at most a bounded number of contacts. -/
theorem direction_six_blocked (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (he : extra (roots h) (code u) ≠ 0) :
    (blocked h (code u)).card ≤ (h.gcd 446185740)*1331 ∧
      (blocked h (code u)).card ≤ 593873219940 := by
  obtain ⟨t,ht,_⟩ := convex hh hv hu hp
  have a := general hh hv hu hp ht
  have hc := (tangent a.pos hv hu hp (mem_sdiff.mp ht).1).1
  have hb := bound a (by rwa [hc]) (by rwa [hc])
  rw [hc] at hb
  exact ⟨hb,hb.trans ((limit_le h).trans (by decide))⟩

/-- The class count drops from the continuum to a finite positive number and then to zero. -/
theorem direction_six_transition (hn : 55002 ≤ n) (hc : Cardinal.mk (Spectrum.classes n 3 m) = 𝔠)
    (hw : m ≠ floorCount (n-2)) (ht : m ≠ Triple.value (n-2)) :
    (Spectrum.classes n 4 m).Finite ∧ 0 < (Spectrum.classes n 4 m).ncard ∧
    n-2 ≤ 2*(Spectrum.classes n 4 m).ncard + capB (n-2) ∧
    ∀ d ≥ 5, Spectrum.classes n d m = ∅ := by
  obtain ⟨hv,_⟩ := (direction_six_infinite hn (by decide)).1.mp hc
  obtain ⟨hf,hp,hl⟩ := Tangencies.finite hn hv ((direction_six_variants hn hv).1.mp hc) hw ht
  exact ⟨hf,hp,hl,fun d hd => Tangencies.none hn hd ht⟩

theorem direction_six_narrow (hh : 40 < h) (hv : Even h) :
    (∀ m ∈ variants h, ∃ j, Even j ∧ j ≤ 10^42 ∧ m = floorCount h + j) ∧
    (3*10^21 ≤ h → Triple.value h ∉ variants h) :=
  ⟨fun _ hm => narrow hh hv hm,fun hl => Tangencies.apart hl hv⟩

end Directions
