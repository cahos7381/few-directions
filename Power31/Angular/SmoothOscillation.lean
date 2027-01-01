/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.ShiftError
public import Power31.Angular.SwingAverage

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

variable {T : Table} {a n l : ℕ} {H s d ρ δ : ℝ}

theorem Normal.broad (hn : T.Normal a n) (hp : 0 < n) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/100)
    (hl : 1/4 ≤ s) (hr : s ≤ 3/4) :
    |smooth T.f a n ρ s - s| ≤ flat T.f a n + 1/n := by
  rw [←residual_smooth _ _ _ _ hρ]
  exact (residual_bound T.mono hp hn.start hn.stop).bound
    (show 0 < s-ρ ∧ s-ρ < 1 by constructor <;> linarith)
    (show 0 < s+ρ ∧ s+ρ < 1 by constructor <;> linarith) (by linarith)

theorem Normal.long_difference (hn : T.Normal a n) (hp : 0 < n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/100) (hd : 0 ≤ d) (hd' : d ≤ 1/40)
    (hl : 1/3 ≤ s) (hr : s ≤ 2/3) :
    |swing (smooth T.f a n ρ) s d| ≤ 4*(flat T.f a n + 1/n) := by
  have h₁ := hn.broad hp hρ hρ' (s:=s-d) (by linarith) (by linarith)
  have h₂ := hn.broad hp hρ hρ' (s:=s) (by linarith) (by linarith)
  have h₃ := hn.broad hp hρ hρ' (s:=s+d) (by linarith) (by linarith)
  rw [swing,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem Sample.average (hs : T.Sample a n H) (hn : T.Normal a n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/100)
    (hδ : 0 < δ) (ht : 20*δ ≤ 1/40) (hN : 1 ≤ δ*n) (hn' : 10 ≤ n)
    (hflat : flat T.f a n ≤ δ) (hbin : discount l ≤ δ)
    (he : 200*T.E a n ≤ δ*discount l) (hcost : moveCost l H * T.E a n ≤ 1/40)
    (hd : 0 ≤ d) (hd' : d ≤ 1/2^32) (hl : 1/3 ≤ s-d) (hr : s+d ≤ 2/3) :
    |swing (smooth T.f a n ρ) s d| ≤
      16 * (4*(flat T.f a n + 1/n)/(↑(2^25:ℕ):ℝ)^2 +
        ((160*δ/ρ)*(flat T.f a n+1/n) + shiftCost l H ρ * T.E a n)) := by
  have hm : (↑(2^25:ℕ):ℝ) * d ≤ 1/40 := by
    norm_num
    linarith only [hd']
  have hb : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ), inBand t ρ := by
    intro t hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> constructor <;> linarith only [hl,hr,hd,hρ']
  apply swing_average (m:=2^25) (by positivity) hd hm
  · intro z hz
    obtain ⟨i,j,u⟩ := hs.shift hn hδ ht hN hflat hbin he hz
    exact ⟨_,u.calibrate hn' (by linarith) hcost,u.translate hρ hb⟩
  exact hn.long_difference hs.pos hρ hρ' (by positivity) hm (by linarith) (by linarith)

theorem Sample.oscillation (hs : T.Sample a n H) (hn : T.Normal a n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/100)
    (hN : 1 ≤ (ρ/2^64)*n) (hn' : 10 ≤ n)
    (hflat : flat T.f a n ≤ ρ/2^64) (hbin : discount l ≤ ρ/2^64)
    (he : 200*T.E a n ≤ (ρ/2^64)*discount l) (hcost : moveCost l H * T.E a n ≤ 1/40)
    (hd : 0 ≤ d) (hd' : d ≤ 1/2^32) (hl : 1/3 ≤ s-d) (hr : s+d ≤ 2/3) :
    |swing (smooth T.f a n ρ) s d| ≤
      1/(1000*2^32) * flat T.f a n + (16*shiftCost l H ρ+1) * T.E a n := by
  have hu := hs.average hn hρ hρ' (by positivity) (by linarith only [hρ']) hN hn'
    hflat hbin he hcost hd hd' hl hr
  rw [show 160*(ρ/2^64)/ρ=160/2^64 by field_simp,Nat.cast_pow,Nat.cast_ofNat] at hu
  linarith only [hu,T.atom_error hs.valid (by omega),flat_nonneg T.f a n,T.E_nonneg a n]

end Table

end Directions.BandGap.Lift.Polar
