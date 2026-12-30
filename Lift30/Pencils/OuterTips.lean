/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterKneser
/-!
# How the endpoint deficit controls each occupied orbit
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem in_tip (hh : 0<h) (hx : x≠0) : y∈tip A x h ↔ y∈A ∧ y^h=x^h := by
  rw [tip,mem_inter,mem_layer hh hx]

theorem own_tip (hu : UnitSet A) (hh : 0<h) (hx : x∈A) : x∈tip A x h :=
  (in_tip hh (unit_ne (hu _ hx))).mpr ⟨hx,rfl⟩

theorem tip_sub : tip A x h ⊆ A := inter_subset_left

theorem tip_set (hu : UnitSet A) : UnitSet (tip A x h) := fun _ hy => hu _ (tip_sub hy)

theorem tip_orbit (hh : 0<h) (hx : x≠0) : InOrbit (tip A x h) h := by
  intro a ha b hb
  exact ((in_tip hh hx).mp ha).2.trans ((in_tip hh hx).mp hb).2.symm

theorem orbit_sub (hu : UnitSet A) (hh : 0<h) (hx : x∈A) :
    Directions.layer h x ⊆ fill A h := fun _ hy =>
  (in_fill hh).mpr ⟨_,hx,((mem_layer hh (unit_ne (hu _ hx))).mp hy).symm⟩

theorem hole_bound (hu : UnitSet A) (hh : 0<h) (hx : x∈A) :
    A.card+h ≤ (fill A h).card + (tip A x h).card := by
  have hi := card_le_card (union_subset (fill_sub hh A) (orbit_sub hu hh hx))
  rw [card_union,card_layer hh (unit_ne (hu _ hx))] at hi
  unfold tip
  omega

theorem pair_hole_bound (hu : UnitSet A) (hh : 0<h) (hx : x∈A) (hy : y∈A)
    (hne : y^h ≠ x^h) :
    A.card+2*h ≤ (fill A h).card + (tip A x h).card + (tip A y h).card := by
  have hi := card_le_card (union_subset (union_subset (fill_sub hh A) (orbit_sub hu hh hx))
    (orbit_sub hu hh hy))
  have he : (A ∪ Directions.layer h x) ∩ Directions.layer h y = tip A y h := by
    ext z
    simp only [mem_inter,mem_union,mem_layer hh (unit_ne (hu _ hx)),
      mem_layer hh (unit_ne (hu _ hy)),in_tip hh (unit_ne (hu _ hy))]
    exact ⟨fun ⟨ha,hb⟩ => ⟨ha.resolve_right (fun he => hne (hb.symm.trans he)),hb⟩,
      fun ⟨ha,hb⟩ => ⟨.inl ha,hb⟩⟩
  rw [card_union,he,card_union,card_layer hh (unit_ne (hu _ hx)),
    card_layer hh (unit_ne (hu _ hy))] at hi
  unfold tip at *
  omega

theorem tip_defect (hu : UnitSet A) (hm : UnitSet M) (ha : A.Nonempty)
    (he : InOrbit A h) (hh : 0<h) (hx : x∈M) :
    M.card+A.card≤(A*M).card+(tip M x h).card := by
  obtain ⟨a,ha⟩ := ha
  let X := tip M x h
  have hi : Disjoint (A.image (·*x)) ((M\X).image (a*·)) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,ht⟩ := mem_image.mp hw
    obtain ⟨hy,hne⟩ := mem_sdiff.mp hy
    have hv := congrArg (·^h) ht
    rw [mul_pow,mul_pow,he _ hb _ ha] at hv
    exact hne ((in_tip hh (unit_ne (hm _ hx))).mpr ⟨hy,
      mul_left_cancel₀ (pow_ne_zero _ (unit_ne (hu _ ha))) hv⟩)
  have hs := card_le_card (show A.image (·*x) ∪ (M\X).image (a*·)⊆A*M from union_subset
    (image_subset_iff.mpr fun _ hb => mul_mem_mul hb hx)
    (image_subset_iff.mpr fun _ hy => mul_mem_mul ha (mem_sdiff.mp hy).1))
  have hsub : X⊆M := tip_sub
  have := card_le_card hsub
  rw [card_union_of_disjoint hi,card_image_of_injective _
    (show Function.Injective (·*x) from fun _ _ => mul_right_cancel₀ (unit_ne (hm _ hx))),
    card_image_of_injective _ (show Function.Injective (a*·) from
      fun _ _ => mul_left_cancel₀ (unit_ne (hu _ ha))),card_sdiff_of_subset hsub] at hs
  unfold X at *
  omega

end Directions.BandGap.Lift.Drop.Gram.Three
