module

public import Addenda.Asymptotics.Steps28Subpower
public import Lift30.Background.Rigidity.Escape28Frame

/-!
# Reading power certificates from a fixed family of anchors

Each coordinate of a slope vector is an integral combination of the same
finite list of real numbers. The collection of all tests at finitely many
shifts can be written using one larger list, with no increase in the size
of the integer coefficients.
-/

@[expose] public section
noncomputable section

open Finset Module Polynomial

namespace Directions.BandGap.Escape28.Clock.Steps

variable {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β]
    {a b n : ι → ℝ} {x u v : ℝ} {d j k R : ℕ}

omit [Fintype ι] in
theorem shifted (hn : System a b n x u v) (s : ℝ)
    {φ : Dual ℝ (ι → ℝ)} (hφ : φ ∈ (lower a b d).dualAnnihilator)
    (hj : j ≤ d+1) :
    φ (fun i => (s-a i)^j*n i) = φ n*(s-x)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let p : ℝ[X] := (C s - X)^j
    have hd : p.natDegree ≤ d := by
      have h : (C s-X).natDegree ≤ 1 :=
        (natDegree_sub_le ..).trans (by simp)
      apply (natDegree_pow_le ..).trans
      exact (Nat.mul_le_mul_left j h).trans (by simpa using Nat.le_of_succ_le_succ hj : j*1 ≤ d)
    have hm : (fun i => (s-a i)^j*(u+v*b i)) ∈ lower a b d := by
      refine ⟨p*C u,p*C v,natDegree_mul_le.trans ?_,natDegree_mul_le.trans ?_,fun i => ?_⟩
      · simpa using hd
      · simpa using hd
      simp only [p,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
      ring
    have he : (fun i => (s-a i)^(j+1)*n i) =
        (s-x) • (fun i => (s-a i)^j*n i) + (fun i => (s-a i)^j*(u+v*b i)) := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,pow_succ,← hn i]
      ring
    rw [he,map_add,map_smul,(Submodule.mem_dualAnnihilator φ).mp hφ _ hm,
      ih (Nat.le_of_succ_le hj),smul_eq_mul,pow_succ]
    ring

theorem words (g : α → ℝ) (φ : β → Dual ℝ (ι → ℝ)) (c : β → ι → ℝ) :
    ∃ w : (β × ι × α) → ℝ, ∀ R (n : ι → ℝ), (∀ i, InBox g R (n i)) →
      ∀ t : β, InBox w R (φ t (fun i => c t i*n i)) := by
  classical
  let e (t : β) (i : ι) (j : α) : ι → ℝ := Pi.single i (c t i*g j)
  let w : (β × ι × α) → ℝ := fun ij => φ ij.1 (e ij.1 ij.2.1 ij.2.2)
  refine ⟨w,fun R n h t => ?_⟩
  unfold InBox at h
  choose z hz he using h
  let l (r : β × ι × α) := if r.1 = t then z r.2.1 r.2.2 else 0
  refine ⟨l,fun r => ?_,?_⟩
  · by_cases hr : r.1 = t
    · simpa [l,hr] using hz r.2.1 r.2.2
    simp [l,hr]
  have hv : (fun i => c t i*n i) = ∑ i, ∑ j, z i j • e t i j := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,e,Pi.single_apply]
    rw [← he i]
    simp [word,Finset.mul_sum,zsmul_eq_mul, mul_left_comm,mul_comm,mul_assoc]
  rw [hv]
  simp only [word,Fintype.sum_prod_type,w,l,map_sum,map_zsmul]
  rw [sum_eq_single t]
  · simp
  · intro r _ hr
    simp [hr]
  simp

theorem frame_tests (g : α → ℝ) (hr : Regular a b (d+1)) (k : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (w : β → ℝ), ∀ R (n : ι → ℝ) (x u v : ℝ),
      System a b n x u v → (u ≠ 0 ∨ v ≠ 0) → (∀ i, InBox g R (n i)) →
        ∃ m, Tested k (d+1) w R x m := by
  classical
  obtain ⟨T,hT,h⟩ := finite_tests a b d
  let c (z : T × Option (Fin (k+1))) (i : ι) := match z.2 with
    | none => (1:ℝ)
    | some j => ((j.val:ℝ)-a i)^(d+1)
  obtain ⟨w,hw⟩ := words g (fun t : T × Option (Fin (k+1)) => t.1.val) c
  refine ⟨_,inferInstance,w,fun R n x u v hn hv he => ?_⟩
  obtain ⟨φ,hφ,hf⟩ := h n (hr.outside hn hv)
  have hv₁ : InBox w R (φ n) := by
    simpa [c] using hw R n he (⟨φ,hφ⟩,none)
  obtain ⟨m,hm,hm'⟩ := hv₁
  refine ⟨m,by rwa [hm'],hm,fun j => ?_⟩
  rw [hm',← shifted hn (j.val:ℝ) (hT _ hφ) le_rfl]
  exact hw R n he (⟨φ,hφ⟩,some j)

theorem ratio_of_test {w : β → ℝ} {m : β → ℤ} (h : Tested 0 1 w R x m) : Ratio w x := by
  obtain ⟨z,_,hz⟩ := h.2.2 0
  refine ⟨-z,m,?_,h.1⟩
  have hneg : word w (-z) = -word w z := by simp [word,sum_neg_distrib]
  rw [hneg,hz]
  simp [mul_comm]

end Directions.BandGap.Escape28.Clock.Steps
