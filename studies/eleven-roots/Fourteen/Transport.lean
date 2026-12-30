/-
Few Directions Project. Apache-2.0.
Adapted for the standalone proof of the fourteen-point theorem.
-/
module

public import Fourteen.Base

/-!
# Cyclotomic transport and sign classes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Fourteen.Torsion

open IntermediateField

variable {h e : ℕ} {z : ℂ}

theorem transport (hh : 0 < h) (he : e.Coprime h) (hz : z ≠ 0) :
    ∃ f : ℂ →+ ℂ, f z = 1 ∧ ∀ x ∈ roots h, ∀ c : ℂ, f (x*c) = x^e * f c := by
  let : NeZero h := ⟨hh.ne'⟩
  have hg := Apex.edge_root hh
  have hw : IsAlgebraic ℚ (Apex.edge h) :=
    IsAlgebraic.of_pow hh (by rw [hg.pow_eq_one];exact isAlgebraic_one)
  have hm : minpoly ℚ (Apex.edge h) = minpoly ℚ (Apex.edge h ^ e) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hg hh).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hh)
  let K := ℚ⟮Apex.edge h⟯
  let L := ℚ⟮Apex.edge h ^ e⟯
  let σ : K ≃ₐ[ℚ] L := minpoly.algEquiv hw hm
  let w : K := AdjoinSimple.gen ℚ (Apex.edge h)
  have hσ : σ w = AdjoinSimple.gen ℚ (Apex.edge h ^ e) := minpoly.algEquiv_apply hw hm
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one K hz
  let f : ℂ →+ ℂ := (algebraMap L ℂ).toAddMonoidHom.comp
    (σ.toAlgHom.toRingHom.toAddMonoidHom.comp π.toAddMonoidHom)
  have hf (c : ℂ) : f c = algebraMap L ℂ (σ (π c)) := rfl
  refine ⟨f,by rw [hf,hπ,map_one,map_one],?_⟩
  intro x hx c
  obtain ⟨k,_,rfl⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  rw [hf,hf,show Apex.edge h ^ k * c = w^k • c by
    rw [Algebra.smul_def,map_pow];rfl,map_smul,smul_eq_mul,map_mul,map_pow,hσ,
    map_mul,map_pow,AdjoinSimple.algebraMap_gen,←pow_mul,mul_comm e k,pow_mul]

variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {h m e b : ℕ}
  {R G : ℂ → ℂ → Prop} {u v : ℂ}

def Sign (s : ℂ) := s = 1 ∨ s = -1

theorem Sign.ne {s : ℂ} (hs : Sign s) : s ≠ 0 := by
  rcases hs with rfl|rfl <;> norm_num

theorem Sign.rel {s t : ℂ} (hs : Sign s) (ht : Sign t) :
    ∃ r, Sign r ∧ t = s*r := by
  rcases hs with rfl|rfl
  · exact ⟨t,ht,(one_mul t).symm⟩
  exact ⟨-t,by rcases ht with rfl|rfl <;> simp [Sign],by simp⟩

theorem larger (f : ι → ℂ) (hs : ∀ i ∈ T, Sign (f i)) :
    ∃ s : ℂ, Sign s ∧ ∃ S ⊆ T, T.card ≤ 2*S.card ∧ ∀ i ∈ S, f i = s := by
  classical
  have hc := card_filter_add_card_filter_not (s := T) (fun i => f i = 1)
  by_cases he : T.card ≤ 2*(T.filter (fun i => f i = 1)).card
  · exact ⟨1,Or.inl rfl,_,filter_subset ..,he,fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨-1,Or.inr rfl,T.filter (fun i => ¬f i = 1),filter_subset ..,by omega,
    fun i hi => (hs i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2⟩

def Scaled (T : Finset ι) (x y : ι → ℂ) (h : ℕ) (u v : ℂ) : Prop :=
  ∀ i ∈ T, u*x i ∈ roots h ∧ v*y i ∈ roots h

theorem Scaled.part (hm : 0 < m) (a : Scaled T x y (2*m) u v) :
    ∃ s t : ℂ, Sign s ∧ Sign t ∧ ∃ S ⊆ T,
      T.card ≤ 4*S.card ∧ ∀ i ∈ S, (u*x i)^m = s ∧ (v*y i)^m = t := by
  obtain ⟨s,hs,S,hS,h₁,f⟩ := larger (T := T) (fun i => (u*x i)^m)
    (fun i hi => Polar.half_sign hm (a i hi).1)
  obtain ⟨t,ht,U,hU,h₂,g⟩ := larger (T := S) (fun i => (v*y i)^m)
    (fun i hi => Polar.half_sign hm (a i (hS hi)).2)
  exact ⟨s,t,hs,ht,U,hU.trans hS,by omega,fun i hi => ⟨f i (hU hi),g i hi⟩⟩

def Free (T : Finset ι) (x y : ι → ℂ) (R : ℂ → ℂ → Prop) : Prop :=
  ∀ i ∈ T, ∀ s t, Sign s → Sign t → R (s*x i) (t*y i) → s = 1 ∧ t = 1

/-- An arbitrary finite set of pairs of vertices on independently
rotated regular polygons. Passing to a common multiple costs nothing. -/
structure Arcs (T : Finset ι) (x y : ι → ℂ) (h : ℕ) : Prop where
  left : ∀ i ∈ T, ‖x i‖ = 1
  right : ∀ i ∈ T, ‖y i‖ = 1
  scales : ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Scaled T x y h u v

end Fourteen.Torsion
