/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeRows

/-!
# A uniform local inverse bound with only a global conic condition
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


theorem shade_words (q D H V : ℕ) :
    ∃ F G N J t : ℕ, 0 < F ∧ 0 < G ∧
      ∀ {P : Finset ℂ} {B S : ℕ},
      Rank.Projection.Clean P → LineBound P B → F*(B+1)^G < S →
      SmallTraces P P.card N →
      V*(lit P J t).card ≤ P.card^2 ∧
      ∀ {U : Finset ℂ} {i r k} {E : Finset (ℂ × ℂ)} {f g : ℂ → ℂ},
        Within P U i r (D*S) → U.card ≤ D*S →
        E ⊆ U ×ˢ U → Disjoint E (lit P J t) → (∀ e ∈ E, Word P H f g e) →
        (∀ e ∈ E, tick P e.1 e.2/S = k) → q*E.card < S^2 := by
  obtain ⟨C,hc,h⟩ := unmasked_words (2*q) D H
  let W := 2*C*D
  let a := 4*q*W
  let J := a*(2*((D+1)^2*20102))+1
  let t := 4*(V*rate J)*toll (5024*J)+1
  let N := 4*(V*rate J)^2
  let F := C+11*C+2*(C*(4*(2*C*D+1)))+J+a*(rate J*remainder J t)
  refine ⟨F,Rich.power C+1,N,J,t,by unfold F;omega,Nat.succ_pos _,?_⟩
  intro P B S hp hb ht hg
  have hF : F < S := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) ht
  have hJ : 0 < J := Nat.succ_pos _
  refine ⟨lit_small hp hJ (Nat.lt_succ_self _) hg,?_⟩
  intro U i r k E f g hw hu he hd h₁ h₂
  let Z := mask P U S C
  have h₃ : 2*q*(E \ Z).card < S^2 :=
    h hp hb hw.1 hu (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show C ≤ F by unfold F;omega)) ht)
      (by unfold F at hF;omega) (sdiff_subset.trans he) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
      (fun _ h => h₁ _ (mem_sdiff.mp h).1) (fun _ h => h₂ _ (mem_sdiff.mp h).1)
  have h₄ : a*(E ∩ Z).card ≤ W*(2*S^2) := by
    apply masked_words hp hu (by unfold F at hF;omega) hJ (by unfold F at hF;omega)
      (Nat.le_succ _) _ hw hd
    exact (show a*(rate J*remainder J t) ≤ S by unfold F at hF;omega).trans
      (Nat.le_self_pow (by decide) _)
  have h₅ : 2*q*(E ∩ Z).card ≤ S^2 := by
    by_cases hD : D = 0
    · rw [hD,zero_mul] at hu
      have hu' : U = ∅ := card_eq_zero.mp (by omega)
      rw [hu',empty_product] at he
      have he' := subset_empty.mp he
      simp [he']
    have hW : 0 < W := by unfold W;positivity
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*W by positivity)
    calc
      _ = a*(E ∩ Z).card := by unfold a;ring
      _ ≤ W*(2*S^2) := h₄
      _ = _ := by ring
  have h₆ := congrArg (q*·) (card_sdiff_add_card_inter E Z)
  rw [mul_add] at h₆
  rw [mul_assoc] at h₃ h₅
  omega

end Directions.BandGap.Lift.Shelves
