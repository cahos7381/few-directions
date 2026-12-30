module

public import Lift30.Background.Supports.StrideCeiling

/-!
# A consecutive run must visit a different occupied layer at every step
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

variable {U H X : Finset ℂˣ}

theorem root_divisor (hs : coords U⊆roots N) (h₁ : 1∈U) (hp : 0<N)
    (o : Completion U H X) : H.card∣N := by
  have hh : H⊆U*U :=
    (subset_mul_right H (show (1:ℂˣ)∈U*U from by simpa using mul_mem_mul h₁ h₁)).trans
      o.stable.subset
  have ht : roots H.card⊆roots N := by
    rw [←o.group.coords_eq_roots]
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp (hh hu)
    exact mul_mem_roots hp (hs (mem_coords.mpr hv)) (hs (mem_coords.mpr hw))
  have hv := isPrimitiveRoot_exp _ o.positive.ne'
  exact hv.dvd_of_pow_eq_one _ ((mem_roots hp).mp (ht ((mem_roots o.positive).mpr hv.pow_eq_one)))

theorem skip (hk : k*h<N) (hd : h∣N) : (k+1)*h≤N := by
  obtain ⟨i,rfl⟩ := hd
  rw [mul_comm h i] at hk ⊢
  exact Nat.mul_le_mul_right h (Nat.lt_of_mul_lt_mul_right hk)

theorem trace_sub (ha : arc g t⊆coords U) (h : ℕ) :
    arc (g^h) t⊆phases h U := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hz
  obtain ⟨u,hu,he⟩ := mem_image.mp (ha (mem_arc.mpr ⟨i,hi,rfl⟩))
  refine mem_image.mpr ⟨u,hu,?_⟩
  change (u:ℂ)^h=(g^h)^i
  rw [he,←pow_mul,mul_comm,pow_mul]

theorem visit (hg : IsPrimitiveRoot g N) (ha : arc g t⊆coords U)
    (hd : H.card∣N) (hl : (U*U).card<N) (o : Completion U H X) :
    t≤(phases H.card U).card := by
  let k := (phases H.card U).card
  have hk : k*H.card<N := by
    rw [show k*H.card=X.card from o.size.symm]
    obtain ⟨x,hx⟩ := o.nonempty.mono o.contain
    have ht := card_le_card (translate_subset_mul (B:=X) hx)
    rw [card_translate,o.product] at ht
    omega
  have hp : 0<N := by omega
  have hx := short_step o.positive hg (skip hk hd)
  by_contra! h
  have hz := card_le_card ((image_mono _ (range_mono h)).trans (trace_sub ha H.card))
  change (arc (g^H.card) (k+1)).card≤k at hz
  rw [hx.card (pow_ne_zero _ (hg.ne_zero hp.ne')) le_rfl] at hz
  omega

end Turn.Run

end Directions
