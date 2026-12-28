module

public import Directions.Occupancy.NearTwo

/-!
# Small axes for a second grid on unbounded conics

Given a single exceptional point p, the graph is now moved independently
along both parameter axes. A large overlap with the conic's chord directions
would imply quadratically many distinct graphs on a linear grid.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace SecondGrid

open Grid

variable {A P : Finset ℂ} {p : ℂ} {U : Finset ℝ}

theorem third_sum (hn : U.Nonempty) (hl : (U+U).card ≤ 4*U.card) :
    (3 • U).card ≤ 64*U.card := by
  have he := pluennecke_ruzsa_inequality_nsmul_add hn U 3
  have hp : 0 < (U.card : ℚ≥0) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hh : ((U + U).card : ℚ≥0) / U.card ≤ 4 :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast hl)
  have hc := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) hp.le)
  rw [show (4 : ℚ≥0) ^ 3 = 64 by norm_num] at hc
  exact_mod_cast hc

theorem third_product (hn : U.Nonempty) (hu : ∀ x ∈ U, x ≠ 0) (hl : (U*U).card ≤ 4*U.card) :
    (U^3).card ≤ 64*U.card := by
  let f (x : ↥U) := Units.mk0 x.val (hu _ x.property)
  let T := univ.image f
  have he : T.image (Units.coeHom ℝ) = U := by
    ext x
    rw [show T = univ.image f from rfl,image_image,mem_image]
    exact ⟨fun ⟨y,_,he⟩ => (show y.val = x from he) ▸ y.property,
      fun hx => ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  have inj : Function.Injective (Units.coeHom ℝ) := Units.val_injective
  rw [← he,← image_mul,card_image_of_injective _ inj,
    card_image_of_injective _ inj] at hl
  rw [← he,← image_pow,card_image_of_injective _ inj,
    card_image_of_injective _ inj]
  exact third_power_le 4 (Nonempty.of_image (he.symm ▸ hn :
    (T.image (Units.coeHom ℝ)).Nonempty)) hl

theorem chart_double {op : ℝ → ℝ → ℝ} {f : ℂ → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f (code (x-y)) = op x.re y.re)
    (hl : (codes A).card ≤ 3*A.card) {D : Finset ℝ}
    (hd : ∀ t ∈ D, ∃ x ∈ A, ∃ y ∈ A, op x.re y.re = t) : D.card ≤ 4*A.card := by
  have hs : D ⊆ (codes A).image f ∪ A.image (fun t => op t.re t.re) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hd _ hz
    by_cases he : x = y
    · exact mem_union_right _ (mem_image.mpr ⟨y,hy,by rw [he]⟩)
    exact mem_union_left _ (mem_image.mpr ⟨_,code_sub_mem hx hy he,hf x hx y hy he⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by omega)))

theorem overlap_many (hg : General P) (hs : A ⊆ P)
    (hp : p ∈ P) (hn : p ∉ A)
    (hl : 2*A.card ≤ (codes A).card+4) (hm : 10*(codes P).card ≤ 21*A.card)
    {g : ℂ → ℝ} (hi : Set.InjOn g ↑A) :
    ∃ T ⊆ A, 32*(A.card/50) ≤ T.card ∧
      ∀ t ∈ T, g t ≠ g p ∧ fan p t ∈ codes A := by
  obtain ⟨V,hv,hc,he⟩ := hg.fan_overlap hp hs hn
  obtain ⟨T,ht,hn',hf⟩ := avoid_value (hi.mono (show (V : Set ℂ) ⊆ A from hv)) (g p)
  exact ⟨T,ht.trans hv,by omega,fun t h => ⟨hf t h,he t (ht h)⟩⟩

theorem impossible {ι : Type*} {R : ι → Pt → Prop} {X Y : Finset ℝ} {I : Finset ι} {a : ℕ}
    (ha : 10^30 ≤ a) (hx : X.card ≤ 4*a) (hy : Y.card ≤ 64*a) (hi : a*a ≤ I.card)
    (hh : ∀ i ∈ I, Hits (R i) X Y (32*(a/50))) (ho : ∀ i ∈ I, Orderable (R i))
    (hd : DeterminedByThree R I) : False := by
  have hb := family_bound (by decide : 0 < 3300) (by omega : 8 ≤ a/50)
    (hx.trans (by omega)) (hy.trans (by omega)) hh ho hd
  have hc : constant 3300 < 10^30 := by decide +kernel
  have hle : a*a ≤ constant 3300*a := (hi.trans hb).trans (Nat.mul_le_mul_left _ (by omega))
  have := Nat.le_of_mul_le_mul_right hle (by omega)
  omega

end SecondGrid

end Directions
