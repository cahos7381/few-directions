/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgSimplex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Inverting a logarithmic cap, with an arbitrary limiting boundary price. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

variable {a g b p l : ℝ}

theorem lower (ha : 0≤a) (hg : 0≤g) (hb : 1≤b) (d m : ℕ) (hn : 1≤n) :
    (n:ℝ) ≤ exp (MixedSharp.envelope d a g b (↑(n+m:ℕ):ℝ)) := by
  let t := (↑(n+m:ℕ):ℝ)
  have ht : 1≤t := by unfold t;exact_mod_cast (by omega : 1≤n+m)
  have ht' : 0<t := zero_lt_one.trans_le ht
  have hn' : 0<(n:ℝ) := by positivity
  apply (log_le_iff_le_exp hn').mp
  calc
    log n ≤ log t := log_le_log hn' (Nat.cast_le.mpr (Nat.le_add_right ..))
    _ ≤ b*log t*t^d := (le_mul_of_one_le_left (log_nonneg ht) hb).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (log_nonneg ht)) (one_le_pow₀ ht))
    _ = b*(log t/t)*t^(d+1) := by rw [pow_succ];field_simp
    _ ≤ MixedSharp.envelope d a g b t := by
      unfold MixedSharp.envelope
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem scale {f : ℕ → ℝ} {Good : ℕ → Prop} (d m : ℕ)
    (ha : 0≤a) (hg : 0≤g) (hb : 1≤b) (hf : Tendsto f atTop (𝓝 p))
    (hp : ∀ᶠ n : ℕ in atTop,Good n ∧ 0≤f n) (ht : p^(d+1)*a<l) :
    ∀ᶠ k : ℕ in atTop,1≤k ∧ ∃ n : ℕ,2≤n ∧ Good n ∧
      MixedSharp.envelope d a g b (↑(n+m:ℕ):ℝ) ≤ log k ∧ (f n/n)^(d+1)*log k<l := by
  have hv := (hf.pow (d+1)).mul (MixedSharp.envelope_limit d (1+m) a g b)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    (hp.and (hv.eventually (gt_mem_nhds ht))))
  let E := fun n : ℕ => MixedSharp.envelope d a g b (↑(n+m:ℕ):ℝ)
  have h₀ : 1≤N := le_trans (by decide : 1≤2) (hN N le_rfl).1
  have hl : ∀ n : ℕ,1≤n → (n:ℝ)≤exp (E n) := fun _ hn => lower ha hg hb d m hn
  have h₁ : ∀ᶠ k : ℕ in atTop,exp (E N)≤(k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,h₁] with k hk hk'
  obtain ⟨n,hn,hlo,hhi⟩ := sandwich hl h₀ hk'
  obtain ⟨hn',⟨hgood,hpos⟩,he⟩ := hN n hn
  have hu := log_le_log (by positivity) hhi.le
  rw [log_exp] at hu
  refine ⟨hk,n,hn',hgood,?_,lt_of_le_of_lt ?_ he⟩
  · simpa only [log_exp] using log_le_log (exp_pos _) hlo
  rw [div_pow,div_mul_eq_mul_div]
  dsimp only [E] at hu
  rw [Nat.add_assoc] at hu
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu (by positivity : 0≤(n:ℝ)^(d+1)))
    (pow_nonneg hpos (d+1))).trans' (by rw [mul_div_assoc])

theorem enough (hk : 1≤k) (hn : 1≤n) (h₀ : 0∈B) {D : ℕ} {Q : Fin D → ℂˣ}
    (hY : log (↑((levels Q m).card*B.card*n^2:ℕ):ℝ)≤log k) :
    (levels Q m).card*B.card*n^2≤k := by
  have hq := card_pos.mpr (show (levels Q m).Nonempty from ⟨_,Wulff.one Q m⟩)
  have hb := card_pos.mpr (show B.Nonempty from ⟨_,h₀⟩)
  exact Nat.cast_le.mp ((log_le_log_iff (by positivity) (by positivity)).mp hY)

end MixedMahler

end ComplexGap

end Directions.Critical
