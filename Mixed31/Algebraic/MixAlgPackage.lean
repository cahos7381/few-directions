/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgPrice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Retaining a common scale for the offset generators. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

open Algebraic IntermediateField

theorem translate_scaled {v : Fin r → ℂ} (hp : (↑E : Set ℂ) ⊆ Wulff.letters Q v) :
    ∃ t : ℂ,∃ m : ℕ,E ⊆ Wulff.directions Q (fun i => t*v i) m := by
  obtain ⟨C,hC⟩ := Wulff.bound hp
  let t := power Q (fun _ => C)
  refine ⟨t,D*C,?_⟩
  intro p hp
  obtain ⟨j,a,ha,rfl⟩ := hC p hp
  let b := fun i => C-a i
  have hs : ∑ i,b i ≤ D*C := by
    apply (sum_le_card_nsmul univ b C (fun i _ => Nat.sub_le _ _)).trans
    simp
  have hb := power_mem Q hs
  have he : t = power Q a * power Q b := by
    unfold t power
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [←pow_add,Nat.add_sub_of_le (ha i)]
  refine mem_image.mpr ⟨(j,power Q b),mem_product.mpr ⟨mem_univ _,hb⟩,?_⟩
  change t*v j/power Q b=power Q a*v j
  rw [he,div_eq_iff (Wulff.nonzero hb),mul_right_comm]

theorem scaled_data (v : Fin r → ℂ) (ht : ∀ z∈S,z.2∈Submodule.span ℤ (Wulff.letters Q v)) :
    ∃ F : Data S Q r,∃ t : ℂ,∀ i,F.w i=t*v i := by
  have hs : ∀ z : S, ∃ P : Finset ℂ, (↑P : Set ℂ) ⊆ Wulff.letters Q v ∧
      z.val.2∈Submodule.span ℤ (↑P : Set ℂ) :=
    fun z => Submodule.mem_span_finite_of_mem_span (ht _ z.property)
  choose B hB hm using hs
  let P := S.attach.biUnion B
  have hp : (↑P : Set ℂ) ⊆ Wulff.letters Q v := by
    intro y hy
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp (show y∈P from hy)
    exact hB z hz
  obtain ⟨t,m,h⟩ := translate_scaled hp
  let w := fun i => t*v i
  have hw : ∀ y∈S.image Prod.snd, ∃ c, Word (Wulff.directions Q w m) y c := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    let u : S := ⟨z,hz⟩
    have hu : ∀ p∈B u, p*1∈Wulff.directions Q w m := by
      intro p h
      rw [mul_one]
      exact ‹P ⊆ Wulff.directions Q w m› (mem_biUnion.mpr ⟨u,mem_attach _ _,h⟩)
    simpa only [mul_one] using Word.of_span_mul (hm u) hu
  obtain ⟨c,hc,hW⟩ := Word.uniform hw
  exact ⟨⟨w,m,c,hc,fun _ hz => hW _ (mem_image_of_mem _ hz)⟩,t,fun _ => rfl⟩

theorem scale_span {v : Fin w → ℂ} (c : ℂ)
    (hx : x∈Submodule.span ℚ⟮u⟯ (Set.range v)) :
    c*x∈Submodule.span ℚ⟮u⟯ (Set.range fun i => c*v i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add];exact add_mem h k
  | smul a x _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ a h

theorem package (v : Fin r → ℂ) (b : Fin w → ℂ)
    (ht : ∀ z∈S,z.2∈Submodule.span ℤ (Wulff.letters Q v))
    (h : ∀ i : Fin r,∀ z∈phases f,z*v i ∈ Submodule.span ℚ⟮u⟯ (Set.range b)) :
    ∃ F : Data S Q r,Nonempty (Shift u f F.w w) := by
  obtain ⟨F,t,hF⟩ := scaled_data v ht
  refine ⟨F,shifted F.w (fun i => t*b i) ?_⟩
  intro i z hz
  rw [hF,mul_left_comm]
  exact scale_span t (h i z hz)

end MixedMahler

end ComplexGap

end Directions.Critical
