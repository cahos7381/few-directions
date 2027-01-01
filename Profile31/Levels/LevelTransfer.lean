/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Levels.LevelChart
public import Profile31.Upper.CGTwoUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

/-! The change of coordinates transports any prescribed finite set of
marks. The external pairs cost only a bounded number of directions. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}

theorem Base.bound (h : Base T p z) (A : Finset ℂ) :
    excess A T ≤ leakage T p z (A.image (coord p z)) + T.card^2 := by
  have hv : (directions (scene A T)).card ≤
      (Inactive.images A T p).card + T.card^2 + 1 := by
    apply (card_le_card (Inactive.cover A (h.ext _ h.first) h.ext)).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (Inactive.internal T))) _
  have hm := card_sdiff_add_card_inter (Inactive.images A T p) A
  have hu : (Inactive.images A T p ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have hh := h.link A
  unfold excess
  omega

theorem Base.decode (h : Base T p z) {W B : Finset ℂ} (hw : W.image (coord p z) ⊆ B) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=B.card ∧
      excess A T ≤ leakage T p z B + T.card^2 := by
  let u := Equiv.ofBijective _ h.bij
  let A := B.image u.symm
  have hu : A.image (coord p z) = B := by
    change (B.image u.symm).image u = B
    simp [image_image]
  refine ⟨A,?_,card_image_of_injective _ u.symm.injective,by rw [←hu];exact h.bound A⟩
  exact fun x hx => mem_image.mpr ⟨_,hw (mem_image_of_mem _ hx),u.symm_apply_apply x⟩

theorem Two.algebraic_raw (h : Two T p z) (hn : ¬Flat T) (hi : IsAlgebraic ℚ (p.2/z.2))
    {ε : ℝ} (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      (excess A T:ℝ)*log k ≤
        (k:ℝ)*(dim T p z*log (weightedMass (p.2/z.2))+ε)+(T.card^2:ℕ)*log k := by
  obtain ⟨v,hv⟩ := generators T p z
  have hh := two_upper_mahler h.nonzero (h.positive hn) v h.multiplier hv
    (Height.primitive_nonzero _) (Height.primitive_root hi) he (W.image (coord p z))
  filter_upwards [eventually_ge_atTop 1,hh] with k hk hu
  obtain ⟨B,hB,hk',hb⟩ := hu
  obtain ⟨A,hw,ha,he⟩ := h.decode hB
  rw [measure_identity] at hb
  refine ⟨A,hw,ha.trans hk',?_⟩
  have hl : 0≤log k := log_nonneg (by exact_mod_cast hk)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hl).trans
  rw [Nat.cast_add,add_mul]
  exact add_le_add_left hb _

end Levels

end ComplexGap

end Directions.Critical
