/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryCover
public import Odd31.Boundary.BoundaryLinear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace Boundary

open Complex
variable {p q u v w : ℂ} {A : Finset ℝ} {r s k m K : ℕ} {t : ℝ}

theorem linear_growth (hr : 1 ≤ r) : Growth r (C r) :=
  fun h₀ hn hb hnc hs => linear_slack hr h₀ hn hb hnc hs

theorem long_line (hr : 1 ≤ r) (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x ≠ y)
    (hc : (lines P).card ≤ (sectionLine P x y).card + r*(P.card-(sectionLine P x y).card) + 1)
    (hl : C r*(P.card-(sectionLine P x y).card) < (sectionLine P x y).card) :
    ∃ F : PlaneMap, (∀ p, (F p).im=0 ↔ det (y-x) (p-x)=0) ∧
      (Axial (P.image F) ∨ Rows (P.image F)) :=
  growth_line (linear_growth hr) hp hx hy hn hc hl

theorem long_subset (hp : ¬Collinear ℝ (P : Set ℂ)) (hc : (lines P).card ≤ P.card+1)
    (hs : Q ⊆ P) (hq : Collinear ℝ (Q : Set ℂ)) (hn : 2 ≤ Q.card)
    (hl : C 1*(P.card-Q.card) < Q.card) :
    ∃ F : PlaneMap, (∀ p∈Q, (F p).im=0) ∧ (Axial (P.image F) ∨ Rows (P.image F)) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  have he : Q ⊆ sectionLine P x y :=
    fun _ hz => mem_section.mpr ⟨hs hz,collinear_zero hq hx hy hz⟩
  have hd := card_le_card he
  have hu := Nat.mul_le_mul_left (C 1) (Nat.sub_le_sub_left hd P.card)
  obtain ⟨F,hF,h⟩ := long_line (r:=1) le_rfl hp (hs hx) (hs hy) hxy
    (by rw [one_mul];omega) (by omega)
  exact ⟨F,fun p hz => (hF p).mpr (mem_section.mp (he hz)).2,h⟩

theorem long_cover (hp : ¬Collinear ℝ (P : Set ℂ)) (hc : (lines P).card ≤ P.card+1)
    (hs : Q ⊆ P) (hq : Collinear ℝ (Q : Set ℂ)) (hn : 2 ≤ Q.card)
    (hl : C 1*(P.card-Q.card) < Q.card) :
    ∃ o u w : ℂ, u ≠ 0 ∧ w ≠ 0 ∧ ray u ≠ ray w ∧ (∀ p∈Q, ∃ t : ℝ, p=o+t • u) ∧
      (Axes P o u w ∨ ThreeParallel P o u w) := by
  obtain ⟨F,hF,h⟩ := long_subset hp hc hs hq hn hl
  have hf : F (F.symm 0)=0 := F.apply_symm_apply _
  refine ⟨F.symm 0,F.symm.linear 1,F.symm.linear I,F.symm.linear.map_ne_zero_iff.mpr one_ne_zero,
    F.symm.linear.map_ne_zero_iff.mpr I_ne_zero,independent_axes F.symm,?_,?_⟩
  · intro p hp
    refine ⟨(F p).re,?_⟩
    rw [←map_smul,show (F p).re • (1:ℂ) = F p by apply Complex.ext <;> simp [hF _ hp]]
    rw [←sub_zero (F p),←affine_sub,F.symm_apply_apply,add_sub_cancel]
  exact h.imp (axes_pulled hf) (parallel_pulled hf)


end Boundary


end Directions.Critical
