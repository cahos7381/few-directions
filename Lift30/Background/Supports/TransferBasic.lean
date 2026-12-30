module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pointwise formulae in the complex ultrapower
-/

@[expose] public section

noncomputable section
open Filter Cardinal Polynomial
open scoped Classical
namespace Directions
namespace Transfer

abbrev Ultra := Germ (hyperfilter ℕ : Filter ℕ) ℂ

def ofSeq : (ℕ → ℂ) →+* Ultra := Germ.coeRingHom _

def embed : ℂ →+* Ultra := ofSeq.comp (Pi.constRingHom ℕ ℂ)

instance : CharZero Ultra := (RingHom.charZero_iff embed.injective).mp inferInstance

theorem ofSeq_eq {u v : ℕ → ℂ} :
    ofSeq u = ofSeq v ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), u i = v i :=
  Germ.coe_eq

theorem ofSeq_surjective : Function.Surjective ofSeq := by
  intro x
  exact Germ.inductionOn x (fun u => ⟨u,rfl⟩)

def eval (e : Ultra ≃+* ℂ) (u : ℕ → ℂ) : ℂ := e (ofSeq u)

variable (e : Ultra ≃+* ℂ) (u v : ℕ → ℂ)

theorem eval_zero : eval e (fun _ => 0) = 0 :=
  (e.toRingHom.comp ofSeq).map_zero

theorem eval_one : eval e (fun _ => 1) = 1 :=
  (e.toRingHom.comp ofSeq).map_one

theorem eval_add : eval e (fun i => u i + v i) = eval e u + eval e v :=
  (e.toRingHom.comp ofSeq).map_add u v

theorem eval_sub : eval e (fun i => u i - v i) = eval e u - eval e v :=
  (e.toRingHom.comp ofSeq).map_sub u v

theorem eval_mul : eval e (fun i => u i * v i) = eval e u * eval e v :=
  (e.toRingHom.comp ofSeq).map_mul u v

theorem eval_neg : eval e (fun i => -u i) = -eval e u :=
  (e.toRingHom.comp ofSeq).map_neg u

theorem eval_inv : eval e (fun i => (u i)⁻¹) = (eval e u)⁻¹ := by
  rw [eval,eval,← map_inv₀]
  rfl

theorem eval_div : eval e (fun i => u i / v i) = eval e u / eval e v := by
  rw [eval,eval,eval,← map_div₀]
  rfl

theorem eval_pow (n : ℕ) : eval e (fun i => u i ^ n) = eval e u ^ n :=
  map_pow (e.toRingHom.comp ofSeq) u n

variable {u v}

theorem eval_eq_iff :
    eval e u = eval e v ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), u i = v i := by
  rw [eval,eval,e.injective.eq_iff,ofSeq_eq]

theorem eval_ne_iff :
    eval e u ≠ eval e v ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), u i ≠ v i := by
  rw [Ne,eval_eq_iff,Ultrafilter.eventually_not]

theorem eval_eq (h : ∀ i, u i = v i) : eval e u = eval e v :=
  (eval_eq_iff e).mpr (Eventually.of_forall h)

theorem eval_ne (h : ∀ i, u i ≠ v i) : eval e u ≠ eval e v :=
  (eval_ne_iff e).mpr (Eventually.of_forall h)

theorem eval_eq_zero (h : ∀ i, u i = 0) : eval e u = 0 := by
  rw [← eval_zero e]
  exact eval_eq e h

theorem eval_ne_zero (h : ∀ i, u i ≠ 0) : eval e u ≠ 0 := by
  rw [← eval_zero e]
  exact eval_ne e h

end Transfer
end Directions
