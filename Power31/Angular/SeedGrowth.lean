/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SeedObtain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {T : Table} {g : ℕ → ℝ} {a n i j k m r : ℕ} {K θ β W D : ℝ}

/-- A comparison span determines only the orientation. It need not be
centered at the pair which was selected from the small interval. -/
theorem Seed.orient (h : Seed T a n β W) (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ a+n) :
    ∃ g : ℕ → ℝ, Axis T g ∧ ∃ D : ℝ, 0 < D ∧ D ≤ W ∧
      β ≤ share a n g (-(1024*D)) 0 ∧ β ≤ share a n g D (1024*D) ∧
      ∃ k, a ≤ k ∧ k ≤ a+n ∧ T.f j-T.f i ≤ 2*g k := by
  obtain ⟨f,hf,d,hd,hd',h₁,h₂⟩ := h
  have hh := hf.distance i j
  rw [abs_of_nonneg (sub_nonneg.mpr (T.mono hij))] at hh
  have hp : (∃ k, a ≤ k ∧ k ≤ a+n ∧ T.f j-T.f i ≤ 2*(f k - d/2)) ∨
      (∃ k, a ≤ k ∧ k ≤ a+n ∧ T.f j-T.f i ≤ 2*(d/2 - f k)) := by
    rcases le_total (f i) (f j) with h'|h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hh
      by_cases he : T.f j-T.f i ≤ 2*(f j - d/2)
      · exact Or.inl ⟨j,hi.trans hij,hj,he⟩
      exact Or.inr ⟨i,hi,hij.trans hj,by linarith only [hh,he]⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hh
    by_cases he : T.f j-T.f i ≤ 2*(f i - d/2)
    · exact Or.inl ⟨i,hi,hij.trans hj,he⟩
    exact Or.inr ⟨j,hi.trans hij,hj,by linarith only [hh,he]⟩
  rcases hp with he|he
  · refine ⟨_,hf.recenter (d/2),d/2,by linarith,by linarith,
      h₁.trans (share_mono ?_),h₂.trans (share_mono ?_),he⟩ <;>
      intro k hk <;> unfold band at hk ⊢ <;> constructor <;> linarith only [hk,hd]
  refine ⟨_,hf.flip (d/2),d/2,by linarith,by linarith,
    h₂.trans (share_mono ?_),h₁.trans (share_mono ?_),he⟩ <;>
    intro k hk <;> unfold band at hk ⊢ <;> constructor <;> linarith only [hk,hd]

def lowerShell (D : ℝ) (m : ℕ) := (9/8:ℝ)^m * D
def upperShell (D : ℝ) (m : ℕ) := (32:ℝ)^m * (1024*D)

theorem upperShell_mono (hD : 0 < D) : Monotone (upperShell D) :=
  fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) h) (by positivity)

theorem lowerShell_pos (hD : 0 < D) (m : ℕ) : 0 < lowerShell D m := by
  unfold lowerShell
  positivity

theorem upperShell_pos (hD : 0 < D) (m : ℕ) : 0 < upperShell D m := by
  unfold upperShell
  positivity

theorem share_growth (ht : Transfers T a n K θ) (hg : Axis T g)
    (hK : 1 ≤ K) (hp : 0 < θ) (hD : 0 < D)
    (ha : θ ≤ share a n g (-(1024*D)) 0)
    (hb : θ*K^r ≤ share a n g D (1024*D))
    (hh : room a n g (upperShell D r)) :
    ∀ m ≤ r, θ*K^(r-m) ≤ share a n g (lowerShell D m) (upperShell D m) := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  intro m
  induction m with
  | zero => simpa [lowerShell,upperShell] using fun (_ : 0 ≤ r) => hb
  | succ m ih =>
    intro hm
    have hh' : room a n g (32*upperShell D m) := by
      have hu := hh.mono (upperShell_mono hD hm)
      rwa [upperShell,pow_succ',mul_assoc] at hu
    have hu : 1024*D ≤ upperShell D m := by
      simpa [upperShell] using upperShell_mono hD (Nat.zero_le m)
    have hv := ih (by omega)
    have hx := (le_mul_of_one_le_right hp.le (one_le_pow₀ (n:=r-m) hK)).trans hv
    have hw := ht.expand hg ha hx (lowerShell_pos hD m) hu hh'
    have hz : θ*K^(r-m) = K*(θ*K^(r-(m+1))) := by
      rw [show r-m=r-(m+1)+1 by omega,pow_succ];ring
    rw [hz] at hv
    have hl := le_of_mul_le_mul_left (hv.trans hw) hK'
    simpa only [lowerShell,upperShell,pow_succ',mul_assoc] using hl

end Directions.BandGap.Lift.Polar
