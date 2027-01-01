/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Multiplicative.CGWulffRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The joint outer bound for a finite affine family with several multiplicative generators. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open Two Real

namespace Data

variable {d r : ℕ} {q : Fin d → ℂˣ} {S : Finset Chart} {ε : ℝ} (D : Data S q r)

include D in
theorem upper (hd : 1≤d) (ha : Allowed S q) (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      (((joint S A).card:ℝ)/k)^d*log k/log (log k) ≤ r*(d:ℝ)^(d-1)/d.factorial+ε := by
  let a := (r:ℝ)/d.factorial
  obtain ⟨M,hM,hm⟩ := choose_width hd r S.card he
  let K := D.c*M
  let b := D.radius
  let f : ℕ → ℝ := fun n => major d a b K n
  have hk0 : 1≤K := Nat.mul_pos D.pos hM
  have hK : 1≤(K:ℝ) := by exact_mod_cast hk0
  have hρ : 0≤a := by unfold a;positivity
  have hf : ∀ n : ℕ,1≤n → (n:ℝ)≤f n := by
    intro n hn
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    exact (le_self_pow₀ hn' (show d≠0 by omega)).trans
      (major_lower d hρ (Nat.cast_nonneg b) hK hn')
  have hε := (rate_limit hd a b K S.card M W.card).eventually (gt_mem_nhds hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hε)
  have hN' : 1≤N := (Nat.le_succ 1).trans (hN N le_rfl).1
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop W.card,
    hl.eventually (eventually_ge_atTop (f N))] with k hk hw hL
  obtain ⟨n,hn,hlo,hhi⟩ := sandwich hf hN' hL
  obtain ⟨hn',hε'⟩ := hN n hn
  have hn₁ : 1≤n := hN'.trans hn
  have hn₂ : 1<(n:ℝ) := by exact_mod_cast (show 1<n from hn')
  have hsize := major_fit (d:=d) (r:=r) (b:=b) hk hn₁ hk0 hlo
  obtain ⟨A,hA,hc,hj⟩ := D.finite ha hn₁ hM hw hsize
  have h₁ := (major_lower d hρ (Nat.cast_nonneg b) hK hn₂.le).trans hlo
  have h₂ : log (k:ℝ) ≤ major d a b K ((n:ℝ)+1) := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using hhi.le
  exact ⟨A,hA,hc,(comparison hd hn₂ hρ (Nat.cast_nonneg b) hK h₁ h₂
    (by positivity) hj).trans hε'.le⟩

end Data

end Wulff

open Real

theorem wulff_upper {d r : ℕ} (hd : 1≤d) (_hr : 1≤r) {q : Fin d → ℂ}
    (hq : ∀ i,q i≠0) (v : Fin r → ℂ) {S : Finset Chart}
    (hs : ∀ g∈S,g.1=1 ∨ ∃ i,g.1=q i)
    (ht : ∀ g∈S,g.2∈Submodule.span ℤ
      {x : ℂ | ∃ j : Fin r,∃ a : Fin d → ℕ,x=(∏ i,(q i)^(a i))*v j})
    {ε : ℝ} (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((((S.biUnion fun g => A.image (act g)) \ A).card:ℝ)/k)^d*log k/log (log k) ≤
        r*(d:ℝ)^(d-1)/d.factorial+ε := by
  let Q := fun i => Units.mk0 (q i) (hq i)
  obtain ⟨D⟩ := Wulff.data (q:=Q) v ht
  exact D.upper hd hs he W

end ComplexGap

end Directions.Critical
