module

public import Lift30.Background.Supports.RootLatticesShort

/-!
# Recovering coordinate relations from equality of sublattices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {r p : ℕ} {L : AddSubgroup (Grid r)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {v : Grid r} {i j : Fin r}
theorem read_zero (w : Fin r → W) (h : ∀ x : W, x+x=0 → x=0) (v : Grid r) :
    v+v∈lattice w ↔ weight w v=0 := by
  change (v+v∈evenGrid r ∧ weight w (v+v)=0) ↔ _
  rw [and_iff_right (twice_even v),map_add]
  exact ⟨h _,fun h => by rw [h,add_zero]⟩

theorem read_probe (u w : Fin r → W) (h : ∀ x : W, x+x=0 → x=0)
    (he : lattice u=lattice w) (i j : Fin r) (k : ℕ) :
    u i=k • u j ↔ w i=k • w j := by
  let v := unitVec i true-k • unitVec j true
  have hv : weight u v=0 ↔ weight w v=0 := by rw [←read_zero _ h,he,read_zero _ h]
  simp only [v,map_sub,map_nsmul,apply_weight,ite_true,sub_eq_zero] at hv
  exact hv

theorem read_row [NeZero p] (u w : Fin r → ZMod p) (h : Odd p)
    (he : lattice u=lattice w) (hu : u i=1) (hw : w i=1) : u=w := by
  have ht : ∀ a : ZMod p, a+a=0 → a=0 := by
    intro a ha
    have h₂ : IsUnit (2 : ZMod p) := by
      have hh := ZMod.isUnit_iff_coprime 2 p
      simpa using hh.mpr (Nat.coprime_two_left.mpr h)
    exact h₂.mul_left_cancel (by rw [two_mul,ha,mul_zero])
  funext j
  have hv := read_probe u w ht he j i (u j).val
  rw [hu,hw,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one] at hv
  exact (hv.mp rfl).symm

theorem lattice2_inj : Function.Injective (fun x => lattice (weigh2 x)) := by
  intro a b h
  have hv := read_row (weigh2 a) (weigh2 b) (by decide) h (i:=0) rfl rfl
  exact congrFun hv 1

theorem lattice3_inj : Function.Injective (fun x => lattice (weigh3 x)) := by
  intro a b h
  have hv := read_row (weigh3 a) (weigh3 b) (by decide) h (i:=0) rfl rfl
  exact Prod.ext (congrFun hv 1) (congrFun hv 2)

end Shell

end Directions
