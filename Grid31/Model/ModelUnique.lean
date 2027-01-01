/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Model.ModelGeometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Model

/- Adapted to integer points from Directions.Occupancy.HullFive. -/

abbrev Vec (R : Type*) := Fin 6 → R

def form {R : Type*} (v : Vec R) : Form R := ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩
def vec {R : Type*} (F : Form R) : Vec R := ![F.a,F.b,F.c,F.d,F.e,F.f]

theorem form_vec {R : Type*} (F : Form R) : form (vec F) = F := rfl

def eval (p : Pt) : Vec ℝ →ₗ[ℝ] ℝ where
  toFun q := (form q).val p.1 p.2
  map_add' u v := by simp only [Pi.add_apply,form,Form.val]; ring
  map_smul' c u := by simp only [Pi.smul_apply,form,Form.val,RingHom.id_apply,smul_eq_mul]; ring

def pairing (a b c d : Pt) : Vec ℝ :=
  let u : ℝ := (a.2:ℝ)-b.2
  let v : ℝ := (b.1:ℝ)-a.1
  let w : ℝ := (a.1:ℝ)*b.2-(b.1:ℝ)*a.2
  let r : ℝ := (c.2:ℝ)-d.2
  let s : ℝ := (d.1:ℝ)-c.1
  let t : ℝ := (c.1:ℝ)*d.2-(d.1:ℝ)*c.2
  ![u*r,u*s+v*r,v*s,u*t+w*r,v*t+w*s,w*t]

theorem pairing_eq (a b c d x : Pt) :
    eval x (pairing a b c d) = ((area a b x : ℤ) : ℝ) * ((area c d x : ℤ) : ℝ) := by
  change (form _).val _ _ = _
  simp [pairing,form,Form.val,area]
  ring

variable {T : Points}

theorem basis (hg : General T) (hc : T.card = 5) (x : ↥T) :
    ∃ q : Vec ℝ, ∀ y : ↥T, eval y q = if y = x then 1 else 0 := by
  have hf : (T.erase x.val).card = 4 := by rw [card_erase_of_mem x.property,hc]
  obtain ⟨a,b,c,d,hab,_,_,_,_,hcd,he⟩ := card_eq_four.mp hf
  have hm : ∀ u ∈ ({a,b,c,d} : Points), u ≠ x.val ∧ u ∈ T := by
    rw [← he]
    exact fun _ h => mem_erase.mp h
  obtain ⟨ha,ha'⟩ := hm a (by simp)
  obtain ⟨hb,hb'⟩ := hm b (by simp)
  obtain ⟨hc',hc''⟩ := hm c (by simp)
  obtain ⟨hd,hd'⟩ := hm d (by simp)
  have hn : eval x (pairing a b c d) ≠ 0 := by
    rw [pairing_eq]
    exact_mod_cast mul_ne_zero (hg _ ha' _ hb' _ x.property hab ha hb)
      (hg _ hc'' _ hd' _ x.property hcd hc' hd)
  refine ⟨(eval x (pairing a b c d))⁻¹ • pairing a b c d,?_⟩
  intro y
  rw [map_smul,smul_eq_mul]
  split
  · next h => rw [h,inv_mul_cancel₀ hn]
  next h =>
    have hy : y.val ∈ T.erase x.val := mem_erase.mpr ⟨fun e => h (Subtype.ext e),y.property⟩
    rw [he] at hy
    simp only [mem_insert,mem_singleton] at hy
    rw [pairing_eq a b c d y]
    rcases hy with e|e|e|e <;> simp [e,area,mul_comm]

theorem interpolate (hg : General T) (hc : T.card = 5) (f : ↥T → ℝ) :
    ∃ q : Vec ℝ, ∀ y : ↥T, eval y q = f y := by
  choose g hg' using basis hg hc
  refine ⟨∑ x, f x • g x,?_⟩
  intro y
  simp only [map_sum,map_smul,hg',smul_eq_mul,mul_ite,mul_one,mul_zero]
  exact Fintype.sum_ite_eq y f

def test (T : Points) (j : Fin 6) : Vec ℝ →ₗ[ℝ] ((↥T → ℝ) × ℝ) :=
  (LinearMap.pi (fun x : ↥T => eval x)).prod (LinearMap.proj j)

theorem unique (hg : General T) (hc : T.card = 5) {q v : Vec ℝ}
    (hq : ∀ x ∈ T, eval x q = 0) (hv : ∀ x ∈ T, eval x v = 0) (hn : v ≠ 0) :
    ∃ c : ℝ, q = c • v := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hi : Function.Injective (test T j) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (Vec ℝ) = Module.finrank ℝ ((↥T → ℝ) × ℝ) by
        rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
          Fintype.card_coe,hc,Fintype.card_fin])).mpr
    rintro ⟨f,b⟩
    obtain ⟨u,hu⟩ := interpolate hg hc f
    refine ⟨u + ((b-u j)/v j) • v, Prod.ext ?_ ?_⟩
    · funext x
      change eval x _ = f x
      rw [map_add,map_smul,hv _ x.property,smul_zero,add_zero,hu]
    change u j + ((b-u j)/v j) * v j = b
    rw [div_mul_cancel₀ _ hj]
    ring
  refine ⟨q j / v j,hi (Prod.ext ?_ ?_)⟩
  · funext x
    change eval x q = eval x ((q j / v j) • v)
    rw [map_smul,hq _ x.property,hv _ x.property,smul_zero]
  exact (div_mul_cancel₀ _ hj).symm

end Model

end Directions.Grid
