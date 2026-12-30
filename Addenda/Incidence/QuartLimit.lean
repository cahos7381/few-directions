module

public import Addenda.Incidence.QuartEstimates

/-!
# A quartic law and concentration at the first nonzero offset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

open Filter
open scoped Topology

def density (s : ℕ → Set (Set (Finset ℂ))) (k : ℕ) :=
  ((s (2*k)).ncard:ℝ) / ((↑(2*k : ℕ):ℝ)^4)

theorem sandwich (hn : 55002 ≤ n) (hv : Even n) {a : ℕ}
    (hl : (standard n).ncard ≤ a) (hu : a ≤ (pool n).ncard) :
    ((1:ℝ) - constant / (n:ℝ)) / 96 ≤ (a:ℝ) / (n:ℝ)^4 ∧
    (a:ℝ) / (n:ℝ)^4 ≤ ((1:ℝ) + constant / (n:ℝ)) / 96 := by
  have h₀ : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨h₁,h₂⟩ := errors hn hv
  have he : n^4 ≤ 96*a + constant*n^3 := by omega
  have hf : 96*a ≤ n^4 + constant*n^3 := by omega
  have hr : (n:ℝ)^4 ≤ 96*(a:ℝ)+(constant:ℝ)*(n:ℝ)^3 := by exact_mod_cast he
  have hs : 96*(a:ℝ) ≤ (n:ℝ)^4+(constant:ℝ)*(n:ℝ)^3 := by exact_mod_cast hf
  constructor
  · field_simp
    linarith only [hr]
  field_simp
  linarith only [hs]

theorem convergence (s : ℕ → Set (Set (Finset ℂ)))
    (h : ∀ n, 55002 ≤ n → Even n → standard n ⊆ s n ∧ s n ⊆ pool n) :
    Tendsto (density s) atTop (𝓝 ((1:ℝ)/96)) := by
  have he : Tendsto (fun k : ℕ => (constant:ℝ)/(↑(2*k : ℕ):ℝ)) atTop (𝓝 0) := by
    apply (tendsto_const_div_atTop_nhds_zero_nat (constant:ℝ)).comp
    exact tendsto_atTop_mono (f:=id) (fun k => by simp;omega) tendsto_id
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).add he
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub he
  rw [add_zero] at hu
  rw [sub_zero] at hl
  have ht (k : ℕ) (hk : 27501 ≤ k) := by
    have hn : 55002 ≤ 2*k := by omega
    obtain ⟨hs,hp⟩ := h (2*k) hn (even_two_mul k)
    have hd := (upper hn (even_two_mul k)).1
    exact sandwich hn (even_two_mul k) (Set.ncard_le_ncard hs (hd.subset hp))
      (Set.ncard_le_ncard hp hd)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.div_const _) (hu.div_const _)
    ((eventually_ge_atTop 27501).mono fun k hk => (ht k hk).1)
    ((eventually_ge_atTop 27501).mono fun k hk => (ht k hk).2)


open Filter
open scoped Topology

theorem main_limit :
    Tendsto (density standard) atTop (𝓝 ((1:ℝ)/96)) ∧
    Tendsto (density pool) atTop (𝓝 ((1:ℝ)/96)) ∧
    Tendsto (fun k : ℕ => ((standard (2*k)).ncard:ℝ) / (pool (2*k)).ncard) atTop (𝓝 1) := by
  have hs := convergence standard (fun n hn _ => ⟨Set.Subset.rfl,(standard_mem hn).2⟩)
  have hp := convergence pool (fun n hn _ => ⟨(standard_mem hn).2,Set.Subset.rfl⟩)
  refine ⟨hs,hp,?_⟩
  have h₀ : (1:ℝ)/96 ≠ 0 := by norm_num
  have ht := hs.div hp h₀
  rw [div_self h₀] at ht
  apply ht.congr'
  refine (eventually_ge_atTop (1:ℕ)).mono ?_
  intro k hk
  have hn : (↑(2*k : ℕ):ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply,density,div_div_div_cancel_right₀ (pow_ne_zero 4 hn)]

end Quartic

end Trace

end Directions
