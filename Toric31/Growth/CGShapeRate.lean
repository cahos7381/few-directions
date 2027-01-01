/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The two scale limits for a power set of arbitrary polynomial growth. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open Real

variable {d : ℕ} {ε : ℝ}

theorem target (hd : 1≤d) (r β κ s : ℝ) :
    Tendsto (fun m : ℕ =>
        (price d m+s/(m:ℝ)^2)^d*(r*β*volume d κ m)/d)
      atTop (𝓝 (r*β*κ*(d:ℝ)^(d-1))) := by
  have h₁ := (((vanishes 1).const_add 1).pow d).const_mul (d:ℝ)
  have h₂ := ((h₁.add (vanishes (s+1))).mul ((vanishes 2).const_add 1)).pow d
  have h₃ := ((vanishes 1).const_add κ).const_mul (r*β)
  have h := (h₂.mul h₃).div_const (d:ℝ)
  have he : ((d:ℝ)^d)*(r*β*κ)/d=r*β*κ*(d:ℝ)^(d-1) := by
    have hh : (d:ℝ)^d=(d:ℝ)^(d-1)*d := by rw [←pow_succ,Nat.sub_add_cancel hd]
    rw [hh]
    field_simp
  simp only [add_zero,one_pow,mul_one,he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hz : (d*(1+1/(m:ℝ))^d+(s+1)/m)*(1+2/(m:ℝ)) =
      (price d m+s/(m:ℝ)^2)*((m:ℝ)+2) := by
    unfold price
    field_simp
    ring
  rw [hz,mul_pow,volume]
  ring

theorem radius_limit (hd : 1≤d) (a K s M w : ℝ) :
    Tendsto (fun n : ℕ => (price d M+s/M^2+s*(w+1)/n)^d*normMajor d a 0 K n/d)
      atTop (𝓝 ((price d M+s/M^2)^d*a/d)) := by
  have h := (vanishes (s*(w+1))).const_add (price d M+s/M^2)
  simpa only [add_zero] using ((h.pow d).mul (major_limit hd a 0 K)).div_const (d:ℝ)

end Shape

open Real

namespace Shape

open Wulff Two

variable {D d r : ℕ} {q : Fin D → ℂˣ} {S : Finset Chart} {β κ ε : ℝ}

theorem upper (A : Data S q r) (C : Cover q β) (ha : Allowed S q)
    (hd : 1≤d) (hκ : 0<κ) (hg : Growth q d κ) (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ X : Finset ℂ, W⊆X ∧ X.card=k ∧
      (((joint S X).card:ℝ)/k)^d*log k/log (log k) ≤ r*β*κ*(d:ℝ)^(d-1)+ε := by
  have h₀ := (target hd r β κ S.card).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))
  obtain ⟨M,hM,hm⟩ := ((eventually_ge_atTop 1).and h₀).exists
  let K := max 1 (max (volume d κ M) (width A C M:ℝ))
  let a := r*β*volume d κ M
  let f : ℕ → ℝ := fun n => major d a 0 K n
  have hK : 1≤K := le_max_left ..
  have h₁ : volume d κ M≤K := (le_max_left ..).trans (le_max_right ..)
  have h₂ : (width A C M:ℝ)≤K := (le_max_right ..).trans (le_max_right ..)
  have hA : 0≤a := by
    have := C.nonneg
    unfold a volume
    positivity
  have hf : ∀ n : ℕ,1≤n → (n:ℝ)≤f n := by
    intro n hn
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    exact (le_self_pow₀ hn' (show d≠0 by omega)).trans
      (major_lower d hA le_rfl hK hn')
  have hε := (radius_limit hd a K S.card M W.card).eventually (gt_mem_nhds hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hε)
  have hN' : 1≤N := (Nat.le_succ 1).trans (hN N le_rfl).1
  obtain ⟨N',hN''⟩ := eventually_atTop.mp (hg.window hκ hM (A.m+1+C.offset))
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop W.card,
    hl.eventually (eventually_ge_atTop (f (N+N')))] with k hk hw hL
  obtain ⟨n,hn,hlo,hhi⟩ := sandwich hf (show 1≤N+N' by omega) hL
  obtain ⟨hn',hε'⟩ := hN n (by omega)
  obtain ⟨j,hp,hs⟩ := hN'' n (by omega)
  have hn₂ : 1<(n:ℝ) := by exact_mod_cast (show 1<n from hn')
  obtain ⟨X,hX,hc,hj⟩ := Shape.finite A C ha hd hM (by omega) hw hk hκ hK h₁ h₂ hp hs hlo
  have hu := (major_lower d hA (le_refl 0) hK hn₂.le).trans hlo
  have hv : log (k:ℝ) ≤ major d a 0 K ((n:ℝ)+1) := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using hhi.le
  exact ⟨X,hX,hc,(comparison hd hn₂ hA le_rfl hK hu hv (by positivity) hj).trans hε'.le⟩

end Shape

end ComplexGap

end Directions.Critical
