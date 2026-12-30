/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryTwentyFive
public import Lift30.CapLinear
public import Lift30.Incidence.FanFraction

/-!
# Sharp exception bounds at a real direction ratio
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fraction


open LinearBound Literal
variable {P A : Finset ℂ} {D B : ℕ} {C : ℝ} {f : ℂ → Prop}

theorem general_bound (g : Principal P A f D) (hg : General P) (hd : 2 ≤ D) :
    P.card ≤ A.card + 2*(D-1) := by
  let E := P \ A
  let T := E.erase 0
  have hs : T ⊆ P \ A := erase_subset ..
  have ht : T ⊆ P := hs.trans sdiff_subset
  have he : E.card + A.card = P.card := card_sdiff_add_card_eq_card g.sub
  have hc := pairs_card T
  have hh : (T.image symmetry).card < D := g.count
  by_cases hz : 0 ∈ P
  · have hi : Set.InjOn symmetry ↑T := by
      intro x hx y hy hxy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with he|he
      · exact he
      exact hg.fan_injective hz ht (notMem_erase _ _) hx hy (by simp only [fan,sub_zero,he,code_neg])
    rw [card_image_of_injOn hi] at hh
    have h₁ : E.card ≤ T.card+1 := by unfold T;rw [card_erase_eq_ite];split <;> omega
    omega
  have hn : 0 ∉ E := fun h => hz (mem_sdiff.mp h).1
  have : T = E := erase_eq_of_notMem hn
  rw [this] at hc hh
  omega

theorem eventual (hd : 1 ≤ D) (hc : C < (D:ℝ)+1) (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ (F : PlaneMap) (A : Finset ℂ) (f : ℂ → Prop), Principal (P.image F) A f D := by
  obtain ⟨M,hM⟩ := bounded_chief (D+1) B (by omega)
  obtain ⟨T,hT⟩ := exists_nat_gt ((30*(D:ℝ)^2+1)/(D+1-C))
  refine ⟨max (max M (9000000*(D+1)^7)) T,?_⟩
  intro P hb hn hm
  rw [card_slopes] at hm
  have h₁ := (div_lt_iff₀ (show 0<(D:ℝ)+1-C by linarith)).mp
    (hT.trans_le (Nat.cast_le.mpr (show T ≤ P.card by omega)))
  have h₂ : (lines P).card + 30*D^2+1 < (D+1)*P.card := by
    exact_mod_cast (show ((lines P).card:ℝ)+30*(D:ℝ)^2+1 < (D+1)*P.card by linarith)
  obtain ⟨F,f,A,g⟩ := (hM P hb (by omega) (by omega)).principal_gap hd (by omega) (by omega)
  exact ⟨F,A,f,g⟩

theorem sharp_real (hd : 2 ≤ D) (hc : C < (D:ℝ)+1) (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ X ⊆ P, General X ∧ OnConic X ∧ P.card ≤ X.card+2*D-1 ∧
        (General P → P.card ≤ X.card+2*(D-1)) ∧
        ∀ Y ⊆ P, OnConic Y → 5 ≤ (Y ∩ X).card → Y ⊆ X := by
  obtain ⟨N,hN⟩ := eventual (by omega : 1 ≤ D) hc B
  refine ⟨N,?_⟩
  intro P hb hn hm
  obtain ⟨F,A,f,g⟩ := hN P hb hn hm
  refine ⟨A.image F.symm,?_,g.gen.image_affine F.symm,g.conic.image_affine F.symm,?_,?_,?_⟩
  · simpa only [image_affine_symm] using image_mono F.symm g.sub
  · have hl := g.bound
    rw [card_image_of_injective _ F.injective] at hl
    rw [card_image_of_injective _ F.symm.injective]
    omega
  · intro hg
    have hl := general_bound g (hg.image_affine F) hd
    rw [card_image_of_injective _ F.injective] at hl
    rwa [card_image_of_injective _ F.symm.injective]
  intro Y hy hY hcard
  have hh : 5 ≤ (Y.image F ∩ A).card := by
    have h := image_mono F (show Y ∩ A.image F.symm ⊆ A.image F.symm from inter_subset_right)
    have h₀ : (A.image F.symm).image F = A := by simp [image_image, Function.comp_def]
    rw [h₀] at h
    have he := card_le_card (subset_inter (image_mono F
      (show Y ∩ A.image F.symm ⊆ Y from inter_subset_left)) h)
    rw [card_image_of_injective _ F.injective] at he
    exact hcard.trans he
  have := image_mono F.symm (g.contains (image_mono F hy) (hY.image_affine F) hh)
  rwa [image_affine_symm] at this

end Directions.BandGap.Lift.Fraction
