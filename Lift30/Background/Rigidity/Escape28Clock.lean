module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear recovery of long geometric progressions from a common set of slopes

For anchors (a i,b i), write n i for the slope from (x,y) to that anchor.
The identity (x-a i)n i = y-b i and its homogeneous difference version
yield a fixed finite list of linear tests on n.  At least one test produces
F ≠ 0, and every F x^j up to a prescribed order is a fixed linear form in n.

The argument uses no order, metric or arithmetic on the base field.
-/

@[expose] public section
noncomputable section

open Finset Polynomial Module

namespace Directions.BandGap.Escape28.Clock

variable {K ι : Type*} [Field K] {a b n : ι → K} {x u v : K} {d : ℕ}

/-- The anchor rows of the interpolation matrix have full column rank. -/
def Regular (a b : ι → K) (d : ℕ) : Prop :=
  ∀ P Q : K[X], P.natDegree ≤ d → Q.natDegree ≤ d →
    (∀ i, P.eval (a i)+b i*Q.eval (a i) = 0) → P = 0 ∧ Q = 0

/-- A common variable for ordinary slopes (v = -1) and differences of
slopes from two points with the same x-coordinate (v = 0). -/
def System (a b n : ι → K) (x u v : K) : Prop :=
  ∀ i, (x-a i)*n i = u+v*b i

def lower (a b : ι → K) (d : ℕ) : Submodule K (ι → K) where
  carrier := {f | ∃ P Q : K[X], P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
    ∀ i, f i = P.eval (a i)+b i*Q.eval (a i)}
  zero_mem' := ⟨0,0,by simp,by simp,by simp⟩
  add_mem' := by
    rintro f g ⟨P,Q,hp,hq,hf⟩ ⟨U,V,hu,hv,hg⟩
    refine ⟨P+U,Q+V,(natDegree_add_le ..).trans (max_le hp hu),
      (natDegree_add_le ..).trans (max_le hq hv),fun i => ?_⟩
    simp only [Pi.add_apply,hf,hg,eval_add]
    ring
  smul_mem' := by
    rintro k f ⟨P,Q,hp,hq,hf⟩
    refine ⟨C k*P,C k*Q,natDegree_mul_le.trans ?_,natDegree_mul_le.trans ?_,fun i => ?_⟩
    · simpa using hp
    · simpa using hq
    simp only [Pi.smul_apply,smul_eq_mul,hf,eval_mul,eval_C]
    ring

theorem mul_degree {P : K[X]} (hp : P.natDegree ≤ d) (x u : K) :
    ((C x-X)*P-C u).natDegree ≤ d+1 := by
  apply (natDegree_sub_le ..).trans
  refine max_le (natDegree_mul_le.trans (add_le_add ?_ hp) |>.trans (add_comm 1 d).le) (by simp)
  exact (natDegree_sub_le ..).trans (by simp)

theorem Regular.outside (hr : Regular a b (d+1)) (hn : System a b n x u v)
    (hne : u ≠ 0 ∨ v ≠ 0) : n ∉ lower a b d := by
  rintro ⟨P,Q,hp,hq,he⟩
  obtain ⟨hu,hv⟩ := hr _ _ (mul_degree hp x u) (mul_degree hq x v) (by
    intro i
    simp only [eval_sub,eval_mul,eval_X,eval_C]
    have h := hn i
    rw [he i] at h
    linear_combination h)
  have h₁ := congrArg (Polynomial.eval x) hu
  have h₂ := congrArg (Polynomial.eval x) hv
  simp only [eval_sub,eval_mul,eval_X,eval_C,sub_self,zero_mul,zero_sub,
    eval_zero,neg_eq_zero] at h₁ h₂
  exact hne.elim (· h₁) (· h₂)

theorem System.diff {n' : ι → K} {u' : K} (h : System a b n x u v)
    (h' : System a b n' x u' v) : System a b (n-n') x (u-u') 0 := by
  intro i
  rw [Pi.sub_apply,mul_sub,h i,h' i]
  ring

theorem System.power (hn : System a b n x u v)
    {φ : Dual K (ι → K)} (hφ : φ ∈ (lower a b d).dualAnnihilator)
    {j : ℕ} (hj : j ≤ d+1) :
    φ (fun i => a i^j*n i) = φ n*x^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm : (fun i => a i^j*(u+v*b i)) ∈ lower a b d := by
      refine ⟨X^j*C u,X^j*C v,natDegree_mul_le.trans ?_,natDegree_mul_le.trans ?_,fun i => ?_⟩
      · simpa using Nat.le_of_succ_le_succ hj
      · simpa using Nat.le_of_succ_le_succ hj
      simp only [eval_mul,eval_pow,eval_C,eval_X]
      ring
    have he : (fun i => a i^(j+1)*n i) =
        x • (fun i => a i^j*n i) - (fun i => a i^j*(u+v*b i)) := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,pow_succ,← hn i]
      ring
    rw [he,map_sub,map_smul,(Submodule.mem_dualAnnihilator φ).mp hφ _ hm,
      ih (Nat.le_of_succ_le hj),smul_eq_mul,pow_succ]
    ring

theorem finite_tests [Fintype ι] (a b : ι → K) (d : ℕ) :
    ∃ T : Finset (Dual K (ι → K)),
      (∀ φ ∈ T, φ ∈ (lower a b d).dualAnnihilator) ∧
      ∀ n : ι → K, n ∉ lower a b d → ∃ φ ∈ T, φ n ≠ 0 := by
  classical
  let S := (lower a b d).dualAnnihilator
  let _ : Module.Free K S := Module.Free.of_divisionRing K S
  let B := Module.finBasis K S
  let T := univ.image (fun i => (B i).val)
  refine ⟨T,?_,?_⟩
  · intro φ hφ
    obtain ⟨i,_,rfl⟩ := mem_image.mp hφ
    exact (B i).property
  intro n hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hs : f ∈ S := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    exact Submodule.mem_bot K |>.mp (he ▸ (Submodule.mem_map_of_mem hw : f w ∈ (lower a b d).map f))
  let g : S := ⟨f,hs⟩
  let evalN : S →ₗ[K] K := (LinearMap.applyₗ (R := K) (M₂ := K) n).comp S.subtype
  by_contra! h
  apply hf
  change evalN g = 0
  rw [← B.sum_repr g,map_sum]
  exact sum_eq_zero fun i _ => by
    rw [map_smul,show evalN (B i) = 0 from h _ (mem_image_of_mem _ (mem_univ i)),smul_zero]

/-- The finite family is fixed before the candidate x,n is chosen. -/
theorem Regular.certificate [Fintype ι] (hr : Regular a b (d+1)) :
    ∃ T : Finset (Dual K (ι → K)), ∀ (n : ι → K) (x u v : K),
      System a b n x u v → u ≠ 0 ∨ v ≠ 0 →
      ∃ φ ∈ T, φ n ≠ 0 ∧ ∀ j ≤ d+1, φ (fun i => a i^j*n i) = φ n*x^j := by
  obtain ⟨T,ht,h⟩ := finite_tests a b d
  refine ⟨T,fun n x u v hn hne => ?_⟩
  obtain ⟨φ,hφ,hf⟩ := h n (hr.outside hn hne)
  exact ⟨φ,hφ,hf,fun _ hj => hn.power (ht _ hφ) hj⟩

end Directions.BandGap.Escape28.Clock
