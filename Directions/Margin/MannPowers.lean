module

public import Directions.Margin.MannPrime

/-!
# Changing just one prime component of a cyclotomic relation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

theorem basic (hp : p.Prime) (he : ¬p ∣ j*k+1) :
    (j*k+1).Coprime (p*k) := by
  apply Nat.Coprime.mul_right
  · exact (hp.coprime_iff_not_dvd.mpr he).symm
  rw [mul_comm j k,Nat.coprime_mul_left_add_left]
  exact Nat.coprime_one_left _

theorem good (hp : p.Prime) (hk : p ∣ k) (j : ℕ) : ¬p ∣ j*k+1 := by
  rw [← Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hk j)]
  exact hp.not_dvd_one

theorem single_aux (hp : p.Prime) (hj : j < p) (hi : s < j)
    (hs : p ∣ s*k+1) (hd : p ∣ j*k+1) : False := by
  have h : p.Coprime k := hp.coprime_iff_not_dvd.mpr (fun e => good hp e s hs)
  have hb := Nat.dvd_sub hd hs
  rw [Nat.add_sub_add_right,←Nat.sub_mul] at hb
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (h.dvd_of_dvd_mul_right hb)
  omega

theorem single (hp : p.Prime) (hj : j < p) (hi : s < p)
    (hs : p ∣ s*k+1) (hd : p ∣ j*k+1) : s = j := by
  rcases lt_trichotomy s j with he|he|he
  · exact False.elim (single_aux hp hj he hs hd)
  · exact he
  exact False.elim (single_aux hp hi he hd hs)

theorem rotate (a : ι → ℚ) (hh : 0 < h) (hc : j.Coprime h)
    (hf : ∀ i ∈ S, f i ∈ roots h) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0) :
    ∑ i ∈ S, (a i:ℂ)*f i^j = 0 := by
  obtain ⟨σ,h₁,hσ⟩ := Mobius.project hh hc
  have h := congrArg σ hz
  rw [map_sum,map_zero] at h
  refine Eq.trans (sum_congr rfl (fun i hi => ?_)) h
  have hr : σ (f i) = f i^j := by simpa only [h₁,mul_one] using hσ _ (hf _ hi) 1
  rw [← Rat.smul_def,← Rat.smul_def,map_rat_smul,hr]

end Mann

end Directions
