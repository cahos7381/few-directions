/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.BoxTests

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

open Matrix MvPolynomial

/-! Real affine projections of finite Cartesian powers. -/

abbrev Point (d q : ℕ) := Fin d → Fin q
abbrev Var (d : ℕ) := Bool × Option (Fin d)
abbrev Param (d : ℕ) := Var d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Var d) ℝ

variable {d q : ℕ} {u : Param d} {S A : Finset (Point d q)}

def linear (u : Param d) (b : Bool) (x : Point d q) : ℝ :=
  u (b,none) + ∑ i, u (b,some i) * (x i).val

def project (u : Param d) (x : Point d q) : ℂ :=
  ⟨linear u false x,linear u true x⟩

def symbol (b : Bool) (x : Point d q) : Poly d :=
  X (b,none) + ∑ i, X (b,some i) * C ((x i).val : ℝ)

theorem read_symbol (u : Param d) (b : Bool) :
    (eval u) ∘ (symbol (q:=q) b) = linear u b := by
  ext x
  simp [symbol,linear]

def area (p : Point d q × Point d q × Point d q) : Poly d :=
  (symbol false p.2.1 - symbol false p.1) * (symbol true p.2.2 - symbol true p.1) -
    (symbol true p.2.1 - symbol true p.1) * (symbol false p.2.2 - symbol false p.1)

theorem read_area (u : Param d) (x y z : Point d q) :
    eval u (area (x,y,z)) = turn (project u x) (project u y) (project u z) := by
  have hh (b : Bool) (x : Point d q) : eval u (symbol b x) = linear u b x :=
    congrFun (read_symbol u b) x
  simp [area,hh,project,turn,Directions.det]

theorem read_test (u : Param d) (S : Finset (Point d q)) :
    eval u (test S (symbol false) (symbol true)) = 0 ↔ OnConic (S.image (project u)) := by
  rw [test_eval,read_symbol,read_symbol]
  exact test_iff S (project u)

def level (u : Param d) (i : Fin d) : Param d
  | (false,r) => u (false,r)
  | (true,r) => if r = some i then 1 else 0

@[simp] theorem level_re (i : Fin d) (x : Point d q) :
    (project (level u i) x).re = (project u x).re := rfl

@[simp] theorem level_im (i : Fin d) (x : Point d q) :
    (project (level u i) x).im = ((x i).val : ℝ) := by
  change linear _ _ _ = _
  simp [linear,level]

structure Generic (u : Param d) (q : ℕ) : Prop where
  clean : Function.Injective (fun x : Point d q => (project u x).re)
  triple : ∀ x y z : Point d q, turn (project u x) (project u y) (project u z) = 0 →
    ∀ v : Param d, turn (project v x) (project v y) (project v z) = 0
  conic : ∀ S : Finset (Point d q), OnConic (S.image (project u)) →
    ∀ v : Param d, OnConic (S.image (project v))

def read (i : Fin d) : Param d := fun z => if z.2 = some i then 1 else 0

@[simp] theorem read_linear (i : Fin d) (x : Point d q) (b : Bool) :
    linear (read i) b x = ((x i).val : ℝ) := by simp [linear,read]

theorem exists_generic (d q : ℕ) : ∃ u : Param d, Generic u q := by
  let A := univ.image (fun p : Point d q × Point d q => symbol false p.1 - symbol false p.2)
  let B := univ.image (area (q:=q) (d:=d))
  let W := univ.image (fun S : Finset (Point d q) => test S (symbol false) (symbol true))
  obtain ⟨u,h⟩ := avoid (A ∪ B ∪ W)
  refine ⟨u,?_,?_,?_⟩
  · intro x y he
    have hm : symbol false x - symbol false y ∈ A :=
      mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
    have ht := h _ (mem_union_left _ (mem_union_left _ hm))
    have hx (v : Param d) : eval v (symbol false x - symbol false y) =
        linear v false x - linear v false y := by
      rw [map_sub]
      exact congrArg₂ (·-·) (congrFun (read_symbol v false) x) (congrFun (read_symbol v false) y)
    simp only [hx,sub_eq_zero] at ht
    ext i
    have hi := ht he (read i)
    simpa using hi
  · intro x y z he v
    have hm : area (x,y,z) ∈ B := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rw [←read_area] at he ⊢
    exact h _ (mem_union_left _ (mem_union_right _ hm)) he v
  intro S he v
  have hm : test S (symbol false) (symbol true) ∈ W := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rw [←read_test] at he ⊢
  exact h _ (mem_union_right _ hm) he v

theorem Generic.inj (g : Generic u q) : Function.Injective (project (q:=q) u) :=
  fun _ _ he => g.clean (congrArg Complex.re he)

end Directions.BandGap.Lift.Box
