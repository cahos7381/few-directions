/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCTrade

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Coordinates for independent translations over the multiplier field. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

structure Coordinates (q : ℂ) (v : Fin d → ℂ) where
  get : Fin d → ℂ →+ ℂ
  scalar : ∀ (i : Fin d) {a : ℂ}, a ∈ ℚ⟮q⟯ → ∀ x, get i (a*x) = a * get i x
  basis : ∀ i j, get i (v j) = if i=j then 1 else 0

theorem coordinates (hv : LinearIndependent ℚ⟮q⟯ v) : Nonempty (Coordinates q v) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend hv.repr
  let f (i : Fin d) : ℂ →+ ℂ := {
    toFun := fun x => (g x i:ℂ)
    map_zero' := by simp
    map_add' := by intros;simp
  }
  refine ⟨⟨f,?_,?_⟩⟩
  · intro i a ha x
    let z : ℚ⟮q⟯ := ⟨a,ha⟩
    have h : g (a*x) = z • g x := g.map_smul z x
    change (g (a*x) i:ℂ) = a * (g x i:ℂ)
    rw [h,smul_apply,smul_eq_mul,IntermediateField.coe_mul]
  intro i j
  let y : Submodule.span ℚ⟮q⟯ (Set.range v) :=
    ⟨v j,Submodule.subset_span (Set.mem_range_self j)⟩
  have h : g (v j) = Finsupp.single j 1 :=
    (LinearMap.congr_fun hg y).trans (hv.repr_eq_single j y rfl)
  change (g (v j) i:ℂ) = _
  rw [h,Finsupp.single_apply]
  split <;> simp

theorem digits_field {x : ℂ} (hx : x∈digits H q n) : x ∈ ℚ⟮q⟯ := by
  induction n generalizing x with
  | zero =>
    rw [digits,mem_singleton] at hx
    exact hx.symm ▸ zero_mem _
  | succ n ih =>
    obtain ⟨i,_,y,hy,rfl⟩ := digit_mem.mp hx
    exact add_mem (IntermediateField.natCast_mem _ _) (mul_mem (mem_adjoin_simple_self _ _) (ih hy))

theorem offsets_field {x : ℂ} (hx : x∈offsets q H n) : x ∈ ℚ⟮q⟯ := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact div_mem (digits_field hy) (pow_mem (mem_adjoin_simple_self _ _) _)

def boxPoints (v : Fin d → ℂ) (B : Finset ℂ) :=
  (Fintype.piFinset fun _ : Fin d => B).image fun b => ∑ i, b i * v i

end LocalSize

end ComplexGap

end Directions.Critical
