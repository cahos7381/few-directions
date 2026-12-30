module

public import Addenda.Angles.AngleGridFeasible

/-!
# Cramer numerators over the integers and positive rescaling
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

def up (u : Fin n → ℤ) : Fin n → ℝ := fun i => (u i:ℝ)
def extend (A : Matrix (Fin n) (Fin n) ℤ) := A.map (fun a : ℤ => (a:ℝ))

theorem real_cramer (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    M.cramer (M *ᵥ x)=M.det • x := by
  rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem num_cramer (A : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ) :
    up (A.cramer u)=(extend A).cramer (up u) := by
  ext i
  simp only [up,cramer_apply,Int.cast_det,Matrix.map_updateCol,extend]
  rfl

theorem positive_cramer (hA : (extend A).det≠0) (he : extend A *ᵥ x=up u) :
    ∃ (z : Fin n → ℤ) (t : ℝ), 1≤t ∧ up z=t • x ∧
      ∀ i,|z i|=|(A.updateCol i u).det| := by
  have ht : up (A.cramer u)=(A.det:ℝ) • x := by
    rw [num_cramer,←he,real_cramer,Int.cast_det];rfl
  have hn : A.det≠0 := by
    intro h
    apply hA
    exact (Int.cast_det _).symm.trans (by rw [h,Int.cast_zero])
  rcases hn.lt_or_gt with h|h
  · refine ⟨-A.cramer u,-(A.det:ℝ),by exact_mod_cast (show 1≤ -A.det by omega),?_,?_⟩
    · ext i
      simpa [up] using congrArg Neg.neg (congrFun ht i)
    intro i;rw [Pi.neg_apply,abs_neg,cramer_apply]
  exact ⟨A.cramer u,_,by exact_mod_cast (show 1≤A.det by omega),ht,fun i => by rw [cramer_apply]⟩

theorem at_period (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (c : Fin (n+1) → ℤ)
    (hm : ∀ i,band (M i ∘ Fin.succ)) (hc : ∀ i,c i≤1 ∧ 0≤c i) :
    |(M.updateCol 0 c).det|≤((n:ℤ)+1)*2^n := by
  apply column_det
  · intro i
    have he : (M.updateCol 0 c i ∘ Fin.succ)=M i ∘ Fin.succ := by
      ext j
      exact updateCol_ne (Fin.succ_ne_zero j)
    rw [he];exact hm _
  intro i
  rw [updateCol_self,abs_of_nonneg (hc i).2]
  exact (hc i).1

theorem rescale (hy : satisfies B R b y) (hb : ∀ i∈B,0≤b i)
    {a : ℝ} (ha : 1≤a) : satisfies B R b (a • y) := by
  intro i hi
  rw [dotProduct_smul,smul_eq_mul]
  exact (hy _ hi).trans (le_mul_of_one_le_left ((hb _ hi).trans (hy _ hi)) ha)

theorem integer_model {C : ι → Fin (n+1) → ℤ} {f : ι → ℤ} {y : Fin (n+1) → ℝ}
    (hc : ∀ i∈B,band (C i ∘ Fin.succ)) (hf : ∀ i∈B,f i≤1 ∧ 0≤f i)
    (hd : detects B (up ∘ C))
    (hy : satisfies B (up ∘ C) (fun i => (f i:ℝ)) y) :
    ∃ z : Fin (n+1) → ℤ, satisfies B (up ∘ C) (fun i => (f i:ℝ)) (up z) ∧
      |z 0|≤((n:ℤ)+1)*2^n := by
  obtain ⟨x,hx,g,hg,hd',he⟩ := vertex hd hy
  let M := Matrix.of (fun i => C (g i))
  let u := f ∘ g
  have h₀ : (extend M).det≠0 := hd'
  have h₁ : extend M *ᵥ x=up u := funext he
  obtain ⟨z,t,ht,hz,hh⟩ := positive_cramer h₀ h₁
  refine ⟨z,?_,(hh _).trans_le (at_period M u (fun i => hc _ (hg i)) (fun i => hf _ (hg i)))⟩
  rw [hz]
  exact rescale hx (fun i hi => by exact_mod_cast (hf i hi).2) ht

end AngleGrid

end Directions
