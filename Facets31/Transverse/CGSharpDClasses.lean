/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDLattice
public import Facets31.Simplex.SimplexBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! In each lattice class the simplex expansion inequality bounds the
number of available target sites. Averaging on classes counts each
predecessor with total multiplicity one. -/

open Real Fibres LocalSize

variable {d : ℕ} {v : Fin d → ℂ} {q y : ℂ} {B : Finset ℂ}
  {C : Coordinates q v}

theorem pred_expansion (hd : 0<d) (hq : q≠0) (hv : LinearIndependent ℚ v)
    (hp : (pred C (good B q v) y).Nonempty) :
    ∃ e : ℕ, (pred C (good B q v) y).card+e=(cell B (lattice C) y).card ∧
      d^d * (pred C (good B q v) y).card^(d-1) ≤ d.factorial * e^d := by
  let P := pred C (good B q v) y
  let S := P.image (q*·)
  let Y := cell B (lattice C) y
  have hc : S.card=P.card := card_image_of_injective _ (mul_right_injective₀ hq)
  have hs : S ⊆ Y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h,h'⟩ := mem_pred.mp hx
    exact Fibres.member.mpr ⟨image_mem h,h'⟩
  have he : Simplex.Covers S (Y \ S) v := by
    intro z hz i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : q*x+v i∈S
    · exact Or.inl h
    obtain ⟨h₁,h₂⟩ := mem_pred.mp hx
    refine Or.inr (mem_sdiff.mpr ⟨Fibres.member.mpr ⟨successor_mem h₁ i,?_⟩,h⟩)
    rw [add_sub_right_comm]
    exact (lattice C).add_mem h₂ (basis_mem C i)
  have ht := he.power hd hv (hp.image (q*·))
  rw [hc] at ht
  exact ⟨_,by rw [add_comm,←show S.card=(pred C (good B q v) y).card from hc]
              exact card_sdiff_add_card_eq_card hs,ht⟩

theorem average_total (B : Finset ℂ) (C : Coordinates q v) (h : ℂ → ℝ) :
    (∑ y∈B, (∑ x∈pred C (good B q v) y, h x)/size B (lattice C) y) =
      ∑ x∈good B q v, h x := by
  let X := good B q v
  let Y := B
  have he : (∑ y∈Y, (∑ x∈pred C (good B q v) y,h x)/size Y (lattice C) y) =
      ∑ x∈X, ∑ y∈cell Y (lattice C) (q*x), h x/size Y (lattice C) y := by
    simp only [pred,cell,sum_div,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hv : q*x-y∈lattice C ↔ y-q*x∈lattice C := by
      rw [←neg_sub y (q*x),(lattice C).neg_mem_iff]
    rw [hv]
    split <;> simp
  refine he.trans (sum_congr rfl fun x hx => ?_)
  have hy : q*x∈Y := image_mem hx
  have hy' := size_pos (lattice C) hy
  calc
    _ = ∑ _y∈cell Y (lattice C) (q*x), h x/size Y (lattice C) (q*x) := by
      refine sum_congr rfl fun y h' => ?_
      rw [size,size,same_cell Y (Fibres.member.mp h').2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change size Y (lattice C) (q*x)*(h x/size Y (lattice C) (q*x))=h x
      exact mul_div_cancel₀ _ hy'.ne'

theorem charge {F G : ℂ → ℝ}
    (hg : ∀ y∈B, (∑ x∈pred C (good B q v) y,F x) ≤ size B (lattice C) y*G y) :
    (∑ x∈good B q v,F x) ≤ ∑ y∈B,G y := by
  rw [←average_total B C F]
  refine sum_le_sum fun y hy => ?_
  rw [div_le_iff₀ (size_pos (lattice C) hy),mul_comm]
  exact hg y hy

end Directions.Critical.ComplexGap.SharpD
