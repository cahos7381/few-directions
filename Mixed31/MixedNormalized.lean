/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedGrowth
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Integral normalization of the leading term. -/

namespace ComplexGap

namespace Khovanskii

open Polynomial
open scoped Topology Pointwise

theorem diffs_int {F : ℝ → ℝ} {m : ℕ}
    (h : ∀ k : ℕ,m≤k → ∃ a : ℤ,F k=a) (d : ℕ) :
    ∀ k : ℕ,m≤k → ∃ a : ℤ,((fwdDiff (1:ℝ))^[d] F) k=a := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro k hk
    obtain ⟨a,ha⟩ := ih (k+1) (by omega)
    obtain ⟨b,hb⟩ := ih k hk
    refine ⟨a-b,?_⟩
    rw [Function.iterate_succ_apply',fwdDiff,←Nat.cast_succ,ha,hb,Int.cast_sub]

theorem normalized {d : ℕ} {κ : ℝ} {v : ℕ → ℕ}
    (hp : ∃ P : ℝ[X],∀ᶠ n : ℕ in atTop,(v n:ℝ)=P.eval (n:ℝ))
    (hκ : 0<κ) (ht : Tendsto (fun n : ℕ => (v n:ℝ)/(n:ℝ)^d) atTop (𝓝 κ)) :
    ∃ N : ℕ,0<N ∧ κ=(N:ℝ)/d.factorial := by
  obtain ⟨P,hP⟩ := hp
  have he : Tendsto (fun n : ℕ => (v n:ℝ)/(n:ℝ)^P.natDegree)
      atTop (𝓝 P.leadingCoeff) := (leading P).congr' (hP.mono fun _ hp => by rw [←hp])
  have hne : P.leadingCoeff≠0 := by
    intro hz
    have hh := leadingCoeff_eq_zero.mp hz
    have h₀ : Tendsto (fun n : ℕ => (v n:ℝ)/(n:ℝ)^d) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hP] with n hn
      rw [hn,hh,eval_zero,zero_div]
    exact hκ.ne' (tendsto_nhds_unique ht h₀)
  have hd : d=P.natDegree := by
    rcases lt_trichotomy d P.natDegree with h|h|h
    · exact False.elim (hne (tendsto_nhds_unique he (lower_powers ht h)))
    · exact h
    exact False.elim (hκ.ne' (tendsto_nhds_unique ht (lower_powers he h)))
  subst d
  have hκ' := tendsto_nhds_unique ht he
  obtain ⟨m,hm⟩ := eventually_atTop.mp hP
  have h : ∀ n : ℕ,m≤n → ∃ a : ℤ,P.eval (n:ℝ)=a := by
    intro n hn
    exact ⟨v n,by rw [←hm n hn];norm_cast⟩
  obtain ⟨a,ha⟩ := diffs_int (F:=P.eval) h P.natDegree m le_rfl
  rw [P.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,←hκ'] at ha
  have hf := Nat.factorial_pos P.natDegree
  have hp : 0<a := by
    have hpos : 0<(a:ℝ) := ha ▸ mul_pos hκ (Nat.cast_pos.mpr hf)
    exact_mod_cast hpos
  refine ⟨a.toNat,by omega,(eq_div_iff (by positivity)).mpr ?_⟩
  rw [ha,←Int.cast_natCast,Int.toNat_of_nonneg hp.le]

end Khovanskii

namespace Lattice

open scoped Pointwise Topology

theorem normalized_growth {d : ℕ} {B : Finset (Grid d)} (hd : 0<d) (h₀ : 0∈B)
    (hg : AddSubgroup.closure (B : Set (Grid d))=⊤) :
    ∃ N : ℕ,0<N ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial)) := by
  obtain ⟨κ,hκ,h⟩ := growth hd h₀ hg
  obtain ⟨N,hN,rfl⟩ := Khovanskii.normalized (v:=fun n => (n • B).card)
    (khovanskii_add ℝ B) hκ h
  exact ⟨N,hN,h⟩

end Lattice

namespace Mixed

open Label
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid (d+1))}

theorem Coordinates.normalized_growth (h : Coordinates L u q f B) :
    ∃ N : ℕ,0<N ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial)) ∧
      Shape.Asymptotic L (d+1) ((f:ℝ)*((N:ℝ)/(d+1).factorial)) := by
  obtain ⟨κ,hκ,ht,hg⟩ := h.growth
  obtain ⟨N,hN,rfl⟩ := Khovanskii.normalized (v:=fun n => (n • B).card)
    (khovanskii_add ℝ B) hκ ht
  exact ⟨N,hN,ht,hg⟩

theorem Coordinates.transfer (h : Coordinates L u q f B) {κ : ℝ}
    (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ)) :
    Shape.Asymptotic L (d+1) ((f:ℝ)*κ) := by
  obtain ⟨μ,_,ht',hg⟩ := h.growth
  rw [tendsto_nhds_unique ht ht']
  exact hg

theorem Coordinates.transfer_iff (h : Coordinates L u q f B) {κ : ℝ} :
    Shape.Asymptotic L (d+1) ((f:ℝ)*κ) ↔
    Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ) := by
  refine ⟨fun hg => ?_,h.transfer⟩
  obtain ⟨μ,_,ht',hg'⟩ := h.growth
  have hf := h.pos
  rw [mul_left_cancel₀ (by positivity : (f:ℝ)≠0) (tendsto_nhds_unique hg hg')]
  exact ht'

end Mixed

end ComplexGap

end Directions.Critical
