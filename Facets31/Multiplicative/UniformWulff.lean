/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.CGWulff

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Wulff

/-! Uniformity over the multipliers, offsets and marked points if all
offsets occur in a fixed number of single letters. -/

open Two Real
variable {d r : ℕ} {S : Finset Chart}

theorem shift_words (q : Fin d → ℂˣ) (v : Fin r → ℂ)
    (hv : ∀ g∈S,g.2=0 ∨ ∃ j,g.2=v j) :
    ∀ g∈S,Algebraic.Word (directions q v 0) g.2 1 := by
  intro g hg
  rcases hv g hg with he|⟨i,he⟩
  · rw [he]
    exact Algebraic.Word.zero.weaken (by decide)
  apply Algebraic.Word.atom
  exact mem_image.mpr ⟨(i,1),mem_product.mpr ⟨mem_univ _,one q 0⟩,by simp [he]⟩

theorem uniform (hd : 1≤d) (r s w : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (q : Fin d → ℂˣ) (S : Finset Chart) (W : Finset ℂ)
      (v : Fin r → ℂ), Allowed S q → (∀ g∈S,g.2=0 ∨ ∃ j,g.2=v j) →
      S.card≤s → W.card≤w →
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      (((joint S A).card:ℝ)/k)^d*log k/log (log k) ≤ r*(d:ℝ)^(d-1)/d.factorial+ε := by
  let a := (r:ℝ)/d.factorial
  obtain ⟨M,hM,hm⟩ := choose_width hd r s he
  let K := 1*M
  let b := 0+1+d
  let f : ℕ → ℝ := fun n => major d a b K n
  have hk0 : 1≤K := Nat.mul_pos (by decide) hM
  have hK : 1≤(K:ℝ) := by exact_mod_cast hk0
  have hρ : 0≤a := by unfold a;positivity
  have hf : ∀ n : ℕ,1≤n → (n:ℝ)≤f n := by
    intro n hn
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    exact (le_self_pow₀ hn' (show d≠0 by omega)).trans
      (major_lower d hρ (Nat.cast_nonneg b) hK hn')
  have hε := (rate_limit hd a b K s M w).eventually (gt_mem_nhds hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and hε)
  have hN' : 1≤N := (Nat.le_succ 1).trans (hN N le_rfl).1
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop w,
    hl.eventually (eventually_ge_atTop (f N))] with k hk hw hL q S W v ha hv hs hW
  let D : Data S q r := ⟨v,0,1,by decide,shift_words q v hv⟩
  obtain ⟨n,hn,hlo,hhi⟩ := sandwich hf hN' hL
  obtain ⟨hn',hε'⟩ := hN n hn
  have hn₁ : 1≤n := hN'.trans hn
  have hn₂ : 1<(n:ℝ) := by exact_mod_cast (show 1<n from hn')
  have hsize := major_fit (d:=d) (r:=r) (b:=b) hk hn₁ hk0 hlo
  obtain ⟨A,hA,hc,hj⟩ := D.finite ha hn₁ hM (hW.trans hw) hsize
  have h₁ := (major_lower d hρ (Nat.cast_nonneg b) hK hn₂.le).trans hlo
  have h₂ : log (k:ℝ) ≤ major d a b K ((n:ℝ)+1) := by
    simpa only [f,Nat.cast_add,Nat.cast_one] using hhi.le
  have h₃ : factor d S.card M W.card n ≤ factor d s M w n := by
    unfold factor
    gcongr
  exact ⟨A,hA,hc,(comparison hd hn₂ hρ (Nat.cast_nonneg b) hK h₁ h₂
    (by positivity) (hj.trans (div_le_div_of_nonneg_right h₃ (by positivity)))).trans hε'.le⟩

end Wulff

end ComplexGap

end Directions.Critical
