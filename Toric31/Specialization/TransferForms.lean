/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.Transfer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Affine tests for a finite set of unknowns. -/

structure Form (R I : Type*) where
  coeff : I → R
  bias : R

namespace Form

variable {R I K : Type*} [CommRing R] [Field K] [Fintype I]

def eval (φ : R →+* K) (x : I → K) (L : Form R I) :=
  (∑ i, φ (L.coeff i) * x i) + φ L.bias

def lit (r : R) : Form R I := ⟨fun _ => 0,r⟩

def coord (i : I) : Form R I := ⟨fun j => if j=i then 1 else 0,0⟩

def diff (L M : Form R I) : Form R I :=
  ⟨fun i => L.coeff i-M.coeff i,L.bias-M.bias⟩

def scale (r : R) (L : Form R I) : Form R I :=
  ⟨fun i => r*L.coeff i,r*L.bias⟩

variable (φ : R →+* K) (x : I → K)

@[simp] theorem eval_lit (r : R) : eval φ x (lit r)=φ r := by
  simp [eval,lit]

@[simp] theorem eval_coord (i : I) : eval φ x (coord i)=x i := by
  simp [eval,coord,ite_mul]

@[simp] theorem eval_diff (L M : Form R I) : eval φ x (diff L M)=eval φ x L-eval φ x M := by
  simp only [eval,diff,map_sub,sub_mul,sum_sub_distrib]
  ring

@[simp] theorem eval_scale (r : R) (L : Form R I) : eval φ x (scale r L)=φ r*eval φ x L := by
  simp only [eval,scale,map_mul,mul_add,mul_assoc,mul_sum]

end Form

variable {R I K L α : Type*} [CommRing R] [Field K] [Field L] [Fintype I]

def Agrees (C : Finset (Form R I)) (φ : R →+* K) (ψ : R →+* L)
    (x : I → K) (y : I → L) :=
  ∀ f∈C, Form.eval φ x f=0 ↔ Form.eval ψ y f=0

theorem Agrees.symm {C : Finset (Form R I)} {φ : R →+* K} {ψ : R →+* L}
    {x : I → K} {y : I → L} (h : Agrees C φ ψ x y) : Agrees C ψ φ y x :=
  fun f hf => (h f hf).symm

def possible (C : Finset (Form R I)) (φ : R →+* K) (u : ↥C → Prop) :=
  ∃ x : I → K, ∀ f : ↥C, Form.eval φ x f.val=0 ↔ u f

theorem possible_iff (C : Finset (Form R I)) (φ : R →+* K) (u : ↥C → Prop) :
    possible C φ u ↔ soluble φ univ (fun f : ↥C => f.val.coeff) (fun f => -f.val.bias) u := by
  simp only [possible,soluble,residual,linear,Form.eval,map_neg,sub_neg_eq_add]

def Compatible (C : Finset (Form R I)) (φ : R →+* K) (ψ : R →+* L) :=
  ∀ u, possible C φ u ↔ possible C ψ u

variable {C : Finset (Form R I)} {φ : R →+* K} {ψ : R →+* L}

theorem Compatible.symm (h : Compatible C φ ψ) : Compatible C ψ φ :=
  fun u => (h u).symm

theorem Compatible.copy (h : Compatible C φ ψ) (x : I → K) :
    ∃ y : I → L, Agrees C φ ψ x y := by
  obtain ⟨y,hy⟩ := (h (fun f => Form.eval φ x f.val=0)).mp ⟨x,fun _ => Iff.rfl⟩
  exact ⟨y,fun f hf => (hy ⟨f,hf⟩).symm⟩

theorem compatible_along [_root_.Infinite K] [_root_.Infinite L]
    (C : Finset (Form R I)) (φ : R →+* K) {l : Filter α} (ψ : α → R →+* L)
    (h : ∀ x, ∀ᶠ n in l, ψ n x=0 ↔ φ x=0) :
    ∀ᶠ n in l, Compatible C φ (ψ n) := by
  unfold Compatible
  refine Filter.eventually_all.mpr fun u => ?_
  filter_upwards [along φ ψ h univ (fun f : ↥C => f.val.coeff) (fun f => -f.val.bias) u]
    with n hn
  rw [possible_iff,possible_iff]
  exact hn.symm

theorem compatible_kernel [_root_.Infinite K] [_root_.Infinite L]
    (C : Finset (Form R I)) (φ : R →+* K) (ψ : R →+* L)
    (h : ∀ x, ψ x=0 ↔ φ x=0) : Compatible C φ ψ := by
  obtain ⟨_,ha⟩ := (compatible_along C φ (l:=atTop) (fun _ : ℕ => ψ)
    (fun x => Eventually.of_forall fun _ => h x)).exists
  exact ha

end Directions.Critical.ComplexGap.Transfer
