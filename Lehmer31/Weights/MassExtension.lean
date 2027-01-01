/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Weights.MassBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

/-! A rank-one expansion with prescribed eigenvalues. Each step is a
complex triangular extension by one expanding conjugate. -/

open Polynomial Complex
open scoped ComplexConjugate

structure Expansion (V : Type) [AddCommGroup V] [Module ℂ V] (m : ℝ) where
  T : Module.End ℂ V
  onto : Function.Surjective T
  L : V →ₗ[ℂ] ℂ
  E : V → ℝ
  origin : E 0 = 0
  nonneg : ∀ x, 0 ≤ E x
  defect : ∀ x, E (T x) = E x + normSq (L x)
  w : V
  value : L w = ((m-1:ℝ) : ℂ)
  shift : ∀ x (z : ℂ), E (x+z • w) = E x + normSq z * (m-1) + 2*(L x * conj z).re

namespace Expansion

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℝ}

def blank (V : Type) [AddCommGroup V] [Module ℂ V] : Expansion V 1 where
  T := 1
  onto := fun x => ⟨x,rfl⟩
  L := 0
  E := fun _ => 0
  origin := rfl
  nonneg := fun _ => le_rfl
  defect := by simp
  w := 0
  value := by simp
  shift := by simp

variable (D : Expansion V m) (a : ℂ) (c : ℝ)

def extendT : Module.End ℂ (ℂ × V) :=
  ((a • LinearMap.fst ℂ ℂ V) + (c:ℂ) • D.L.comp (LinearMap.snd ℂ ℂ V)).prod
    (D.T.comp (LinearMap.snd ℂ ℂ V))

theorem extendT_apply (x : ℂ × V) : D.extendT a c x = (a*x.1+c*D.L x.2,D.T x.2) := rfl

def extendL : ℂ × V →ₗ[ℂ] ℂ :=
  (c:ℂ) • LinearMap.fst ℂ ℂ V + conj a • D.L.comp (LinearMap.snd ℂ ℂ V)

theorem extendL_apply (x : ℂ × V) : D.extendL a c x = c*x.1 + conj a * D.L x.2 := rfl

theorem extend_onto (ha : a≠0) : Function.Surjective (D.extendT a c) := by
  rintro ⟨u,v⟩
  obtain ⟨x,rfl⟩ := D.onto v
  exact ⟨((u-c*D.L x)/a,x),by rw [extendT_apply];dsimp only; rw [mul_div_cancel₀ _ ha,sub_add_cancel]⟩

theorem complex_step (hc : c*c = normSq a - 1) (u v : ℂ) :
    normSq (a*u+c*v) + normSq v = normSq u + normSq (c*u+conj a*v) := by
  simp only [normSq_add,map_mul,normSq_ofReal,normSq_conj,hc,conj_ofReal,
    mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im]
  ring

def extend (ha : a≠0) (hc : c*c=normSq a-1) : Expansion (ℂ × V) (normSq a*m) where
  T := D.extendT a c
  onto := D.extend_onto a c ha
  L := D.extendL a c
  E := fun x => normSq x.1 + D.E x.2
  origin := by simp [D.origin]
  nonneg := fun x => add_nonneg (normSq_nonneg _) (D.nonneg _)
  defect := by
    intro x
    simp only [extendT_apply,extendL_apply,D.defect]
    linarith [complex_step a c hc x.1 (D.L x.2)]
  w := (c,a • D.w)
  value := by
    rw [extendL_apply]
    dsimp only
    rw [map_smul,D.value,smul_eq_mul,←mul_assoc,mul_comm (conj a) a,mul_conj,
      ←ofReal_mul,hc]
    push_cast
    ring
  shift := by
    intro x z
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_smul,
      smul_eq_mul,D.shift,extendL_apply]
    rw [normSq_add,map_mul,map_mul,normSq_ofReal,hc]
    simp only [map_mul,conj_ofReal,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im,add_re,add_im]
    ring

end Expansion

end MeasureGrowth

end Directions.Critical
