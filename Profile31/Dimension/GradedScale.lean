/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Graded
open Algebraic
variable {P Q : Finset ℂ} {x y u : ℂ} {a b L : ℕ}

open Real

theorem power_choice (d : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ n^(d+1) ≤ m ∧ m ≤ 2^(d+1)*n^(d+1) := by
  let P := fun i : ℕ => i^(d+1) ≤ m
  let n := Nat.findGreatest P m
  have h₁ : P 1 := by simpa [P] using (show 1≤m from hm)
  have hn : 1 ≤ n := Nat.le_findGreatest hm h₁
  refine ⟨n, hn, Nat.findGreatest_spec hm h₁, ?_⟩
  rw [←mul_pow]
  by_contra! h
  have hu : P (n+1) := (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) _).trans h.le
  have hb : n+1 ≤ m := (Nat.le_self_pow (Nat.succ_ne_zero d) _).trans hu
  exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self n) hb hu

theorem scale (d : ℕ) (hb : 0 < b) (hk : 2 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ b^(n^(d+1)) ≤ (2*b)*k ∧
      1+log (1+(k:ℝ)) ≤ 2^(d+1)*(n:ℝ)^(d+1)*(1+log ((2*b:ℕ):ℝ)) := by
  obtain ⟨m,hm,hmk,hml⟩ := Algebraic.scale hb hk
  obtain ⟨n,hn,ha,hc⟩ := power_choice d hm
  refine ⟨n,hn,?_,hml.trans ?_⟩
  · exact (Nat.pow_le_pow_right hb ha).trans
      ((Nat.le_mul_of_pos_left _ hm).trans hmk)
  have hu : 0 ≤ log ((2*b:ℕ):ℝ) := log_nonneg
    (by exact_mod_cast (show 1≤2*b by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem transfer {M r e : ℕ} (d : ℕ) (hM : 0 < M) (he : n*e ≤ r*k)
    (hl : 1+log (1+(k:ℝ)) ≤ 2^(d+1)*(n:ℝ)^(d+1)*(1+log (M:ℝ))) :
    (e:ℝ)^(d+1)*(1+log (1+(k:ℝ))) ≤
      ((2*r:ℝ)^(d+1)*(1+log (M:ℝ)))*(k:ℝ)^(d+1) := by
  have hu : 0 ≤ log (M:ℝ) := log_nonneg (by exact_mod_cast hM)
  have hy : (n:ℝ)*e ≤ r*(k:ℝ) := by exact_mod_cast he
  calc
    _ ≤ (e:ℝ)^(d+1)*(2^(d+1)*(n:ℝ)^(d+1)*(1+log (M:ℝ))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2^(d+1)*((n:ℝ)*e)^(d+1)*(1+log (M:ℝ)) := by rw [mul_pow]; ring
    _ ≤ 2^(d+1)*((r:ℝ)*k)^(d+1)*(1+log (M:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hy _) (by positivity)) (by positivity)
    _ = _ := by rw [←mul_pow, ←mul_assoc, mul_pow (2*(r:ℝ)) (k:ℝ)]; ring

theorem order (he : ∀ z ∈ T, z.2 ≠ 0) (hp : p.2 ≠ 0) (hS : S = T.image (chart p))
    (E : Graded.Envelope q S) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
        (excess A T:ℝ)^(d+1)*(1+log (1+k:ℝ)) ≤ C*(k:ℝ)^(d+1) := by
  have hs : ∀ z ∈ S, z.1 ≠ 0 := by
    rw [hS]
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact div_ne_zero hp (he _ hw)
  let M := 2*E.base
  let r := Algebraic.budget S.card M (T.card^2)
  have hM : 0 < M := Nat.mul_pos (by decide) E.base_pos
  have hr : 0 < r := Algebraic.budget_pos hM
  have hu : 0 ≤ log (M:ℝ) := log_nonneg (by exact_mod_cast hM)
  refine ⟨(2*r:ℝ)^(d+1)*(1+log (M:ℝ)), by positivity, fun k hk => ?_⟩
  obtain ⟨n,hn,hnk,hnl⟩ := scale d E.base_pos hk
  obtain ⟨H,hH⟩ := E.blocks hs hn
  obtain ⟨A,h₀,h₁,ha,hh⟩ := H.cut_scene he hp hS hk hn (hH.trans hnk)
  exact ⟨A,h₀,h₁,ha,transfer d hM hh hnl⟩

end Graded

end ComplexGap


end Directions.Critical
