module

public import Directions.Conic.RimSpectrumEndpoint

/-!
# The precise sequential obstruction to a uniform classification
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimSpectrum

open scoped Classical Pointwise
open Wiring Wiring.Sectors Turn Turn.Petals Jet Corners
variable {n m h : ℕ} {P A : Finset ℂ} {p g : ℂ} {F : PlaneMap}

open Filter

/-- The only hypothesis still needed in the passage to an absolute constant. -/
def Escape : Prop :=
  ∃ Q : ℕ → Finset ℂ,
    (∀ i, General (Q i)) ∧ Tendsto (fun i => (Q i).card) atTop atTop ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (Q i)).card : ℝ) ≤ (3/2 + η) * (Q i).card) ∧
    (∀ i, ¬Chief (Q i) 2)

def InBand (η : ℝ) (n m : ℕ) : Prop := (m:ℝ) ≤ (3/2 + η)*n

theorem escape_iff : ¬Escape ↔
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ P : Finset ℂ, General P → N≤P.card →
      InBand η P.card (lines P).card → Chief P 2 := by
  constructor
  · intro hx
    by_contra! h
    have he (i : ℕ) := h (1/((i:ℝ)+1)) (by positivity) i
    choose Q hg hn hm hc using he
    apply hx
    refine ⟨Q,hg,tendsto_atTop_mono hn tendsto_id,?_,hc⟩
    intro η hη
    have ht : Tendsto (fun i : ℕ => (1:ℝ)/(i+1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with i hi
    exact (hm i).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (le_of_lt hi) _) (by positivity))
  rintro ⟨η,hη,N,h⟩ ⟨Q,hg,hn,hm,hc⟩
  obtain ⟨i,hi,hj⟩ := ((tendsto_atTop.mp hn N).and (hm η hη)).exists
  exact hc i (h _ (hg i) hi hj)

theorem narrow {η : ℝ} (he : η≤1/10) (hm : InBand η n m) : 5*m≤8*n := by
  have hi := hm.trans (mul_le_mul_of_nonneg_right (add_le_add_right he _)
    (Nat.cast_nonneg n))
  have h : (5:ℝ)*m≤8*n := by linarith
  exact_mod_cast h

theorem covers_first {η : ℝ} (he : 0<η) :
    ∃ N : ℕ, ∀ n, N≤n → 2000≤n ∧ InBand η n (3*firstOrder n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/η)
  refine ⟨max N 2000,fun n hn => ?_⟩
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hh : 2<η*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hu : 2*((3*firstOrder n:ℕ):ℝ)≤3*n+3 := by exact_mod_cast (first_bounds hn').2.2
  refine ⟨hn',?_⟩
  unfold InBand
  linarith

theorem covers_low {η : ℝ} (he : 0<η) (hm : 2*m≤3*n) : InBand η n m := by
  have h : 2*(m:ℝ)≤3*n := by exact_mod_cast hm
  unfold InBand
  nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n)]

structure Conclusions (η : ℝ) (N : ℕ) : Prop where
  sharp : rigid_above N
  endpoint : ∀ P : Finset ℂ, General P → N≤P.card → 2*(lines P).card+3=3*P.card →
    (¬fits P ↔ P.card%4=3 ∧ affineClass P=affineClass (model (P.card/2)))
  forms : ∀ P : Finset ℂ, N≤P.card → ∀ m, InBand η P.card m →
    ((General P ∧ (lines P).card=m ∧ ¬fits P) ↔
      ∃ h, m=3*h ∧ (Circular P h ∨ Central P h))
  counts : ∀ n, N≤n → ∀ m, InBand η n m →
    ((∃ P : Finset ℂ, P.card=n ∧ General P ∧ (lines P).card=m ∧ ¬fits P) ↔
      3∣m ∧ 3*firstOrder n≤m)
  least : ∀ n, N≤n → IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card=n ∧ General P ∧
    (lines P).card=m ∧ ¬fits P} (3*firstOrder n)

end RimSpectrum

end Directions
