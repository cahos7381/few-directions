module

public import Addenda.Angles.AngleRaySeparate

/-!
# Pulling the small boundary models back to labelled points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {a : ι} {f : ι → ℝ} {z : ι → ℤ} {M N : ℕ}

theorem normal_up (hf : normalized a f) {e : ι ≃ Fin (n+1)} (he : e a=0) :
    normalized 0 (f ∘ e.symm) :=
  ⟨by simp only [Function.comp_apply,←he,Equiv.symm_apply_apply,hf.1],fun _ => hf.2 _⟩

theorem weak_down {e : ι ≃ Fin (n+1)} (he : e a=0) {v : Fin (n+1) → ℤ}
    (hv : weakGrid 0 (f ∘ e.symm) N v) : weakGrid a f N (v ∘ e) := by
  refine ⟨hv.1,by rw [Function.comp_apply,he,hv.2.1],?_⟩
  intro i j k l t ht
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,fractions] using
    hv.2.2 (e i) (e j) (e k) (e l) t ht

theorem small [Fintype ι] (hf : normalized a f) :
    ∃ N : ℕ,N≤tinyCost (Fintype.card ι) ∧ ∃ v,weakGrid a f N v := by
  obtain ⟨n,hn,e,he⟩ := number a
  obtain ⟨N,hb,v,hv⟩ := tiny (normal_up hf he)
  exact ⟨N,by simpa [tinyCost,hn] using hb,_,weak_down he hv⟩

theorem different [Fintype ι] (hf : normalized a f) (hM : 0<M) (hz : z a=0)
    (hh : f≠fractions M z) :
    ∃ N : ℕ,N≤tinyCost (Fintype.card ι) ∧
      ∃ v,weakGrid a f N v ∧ fractions N v≠fractions M z := by
  obtain ⟨n,hn,e,he⟩ := number a
  have h₀ : (z ∘ e.symm) 0=0 := by simp [←he,hz]
  have h₁ : f ∘ e.symm≠fractions M (z ∘ e.symm) := by
    intro heq
    apply hh;ext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,fractions] using congrFun heq (e i)
  obtain ⟨N,hb,v,hv,hd⟩ := distinct (normal_up hf he) hM h₀ h₁
  refine ⟨N,by simpa [tinyCost,hn] using hb,_,weak_down he hv,?_⟩
  intro heq
  apply hd;ext i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,fractions] using congrFun heq (e.symm i)

end AngleRay

end Directions
