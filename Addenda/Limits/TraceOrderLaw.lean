module

public import Addenda.Limits.TraceOrderCompute

/-!
# A common law for periodic exact orders of geometric data
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}
open Cardinal

def law (n : ℕ) (B : Set ℕ) :=
  (∀ M∈B,tinyCost n<M → ∀ N≥primitiveBound n,M∣N → N∈B) ∧
  (∀ N≥primitiveBound n,N∈B ↔ ∃ d∈basic n B,d∣N) ∧
  0<cycleSize n B ∧ cycleSize n B∣(Icc 1 (tinyCost n)).lcm id ∧
  (∀ h : ℕ,recurs B h ↔ cycleSize n B∣h) ∧ (B.Infinite ↔ seen n B)

theorem orders_law (hr : stable R) (hn : 5≤n) : law n (orders n R) := by
  have hp := class_pattern hr hn
  have hu : 0<n := by omega
  refine ⟨?_,fun _ => basic_union hp hu,cycle_pos ..,cycle_dvd ..,
    fun _ => least_cycle hp hu,(infinite_orders hr hn).trans (wide_iff hr hn)⟩
  intro M hm hl N hN hd
  obtain ⟨d,_,_,hv,hf⟩ := hp _ hm hl
  exact hf _ hN (dvd_trans hv hd)

theorem sweep_infinite (hn : 5≤P.card) :
    (sweeping P).Infinite ↔ (realizations P).Infinite := by
  rw [←sweep_orders,←sweep_catalog,infinite_orders (sweep_stable _) hn,
    infinite_catalog (sweep_stable _) hn]

theorem plain_infinite (hn : 5≤n) :
    (plain n m).Infinite ↔ (Moduli.classes n m).Infinite := by
  rw [Set.infinite_iff_exists_gt,Moduli.infinite_iff hn]
  constructor
  · intro h b
    obtain ⟨N,⟨P,hp,_,hm,ht⟩,hb⟩ := h b
    exact ⟨P,hp,hm,N,ht,hb⟩
  intro h b
  obtain ⟨P,hp,hm,N,ht,hb⟩ := h b
  exact ⟨N,⟨P,hp,ht.fits.ellipse ht.1,hm,ht⟩,hb⟩

theorem data_size (hn : 5≤n) :
    checkInfinite n m k=true ↔ (freeCatalog n (gapData m 0 k)).Nonempty := by
  rw [check_infinite hn,←data_orders,infinite_orders (gap_stable ..) hn,has_free (gap_stable ..) hn]

theorem data_many (hn : 5≤n) (hh : checkInfinite n m k=true) : fullSize n (gapData m 0 k) :=
  ((has_free (gap_stable ..) hn).mp ((data_size hn).mp hh)).size (gap_stable ..) hn

theorem data_finite (hn : 5≤n) (hh : checkInfinite n m k=false) :
    (catalog n (gapData m 0 k)).Finite := by
  apply catalog_finite
  intro hw
  have he := (data_size hn).mpr ((has_free (gap_stable ..) hn).mpr hw)
  exact Bool.false_ne_true (hh.symm.trans he)

end Turn.Frequency

end Directions
