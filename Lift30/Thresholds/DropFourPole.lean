/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropFourCentre
public import Lift30.Thresholds.DropFourEllipse
public import Directions.NearMinimum.OddReduction
public import Directions.NearMinimum.SecantModel

/-!
# Odd size at the four-direction boundary with external poles
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal
variable {n m t : ℕ} {P Q : Finset ℂ} {K : IntermediateField ℚ ℝ}
    {p : ℂ} {F : PlaneMap}

theorem boundary_order (hb : OddBoundary Q p t) (ht : 40 < t)
    (hg : General Q) (ho : Odd Q.card) :
    t=Q.card-1 ∨ 6 ∣ (Q.card+1) := by
  rcases hb with ⟨A,he,hS⟩|⟨hv,x,hx,he⟩
  · subst Q
    obtain ⟨r,D,hform,F,hF⟩ := Solo.normalized hS hg ht
    have hs := hform.size_eq
    rw [←hF,card_image_of_injective _ F.injective,Twin.Short.defect] at hs
    rw [Nat.odd_iff] at ho
    simp only [Nat.even_iff] at hs
    split_ifs at hs <;> omega
  left
  rw [he,card_erase_of_mem (Twin.sub hx),hv.card]
  omega

theorem four_outlying (hg : General P) (hp : Over K P) (hn : 10^6 ≤ P.card)
    (ho : Odd P.card) (hm : (lines P).card + 4 = 2*P.card) (hu : Outlying (P.image F) p t) :
    FourEllipse K P.card ∨ Admissible K (P.card-1) := by
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  have hg' := hg.image_affine F
  have ho' : Odd (P.image F).card := by rwa [hc]
  obtain ⟨ht,hb⟩ := hu.odd_boundary hg' (by omega) (.inl ho') (by omega)
  have h := boundary_order hb ht hg' ho'
  rw [hc] at h
  rcases h with h|h
  · right
    rw [←h]
    apply orbit_admissible hp F (z:=-1) (by omega)
    intro a ha
    apply codes_mono (show onCircle (P.image F) ⊆ P.image F from filter_subset ..)
    rw [hu.regular.dirs]
    exact mem_image.mpr ⟨a,ha,mul_comm ..⟩
  left
  exact ⟨6,six_admissible K,.inl ⟨by decide,by omega⟩⟩

theorem solo_field (hn : 9 ≤ n) (hm : m+4=2*n) (ho : Odd n)
    (ha : Admissible K (n-1)) : FieldCount K n m := by
  let t := n-1
  have ht : t+1 = n := by unfold t;omega
  have he : Even t := by rw [Nat.even_iff];rw [Nat.odd_iff] at ho;omega
  have hv : Twin.Valid t (Twin.pole t 1) := Twin.Admissible.valid (h:=t) (r:=1)
    ⟨⟨by decide,by omega⟩,he,by decide,by omega⟩
  obtain ⟨F,hF⟩ := twin_chart hv ha
  have hs : Solo.config t (Twin.pole t 1) ⊆ Twin.config t (Twin.pole t 1) := subset_insert ..
  have hu : Solo.Valid t (Twin.pole t 1) := ⟨hv.size,hv.off,hv.general.mono hs,hv.contacts⟩
  have hc := hu.direction_count
  rw [hu.card] at hc
  refine ⟨_,by rw [card_image_of_injective _ F.injective,hu.card,ht],
    no_three_iff.mpr (hu.general.image_affine F),?_,?_⟩
  · exact fun z hz => hF z (image_mono F hs hz)
  rw [card_slopes,card_lines_affine]
  omega

end Directions.BandGap.Lift.Drop
