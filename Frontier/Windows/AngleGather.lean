/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePaths

/-!
# Dense extraction for a family supported at both ends
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E U : Finset (ℂ × ℂ)} {A₀ : ℝ}

def TwoSided (P : Finset ℂ) (A : ℝ) (L : ℕ) (e : ℂ × ℂ) :=
  Support P A L e ∧ Support P A L e.swap

def doubled (P : Finset ℂ) (A : ℝ) (k : ℕ) (E : Finset (ℂ × ℂ)) :=
  E.filter fun e => Broad P A k e.1 e.2 ∧ Broad P A k e.2 e.1

theorem doubled_dense (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hb : LineBound P B) (hn : 0 < P.card) (hq : 0 < q) (hh : 18*(12*q)*B ≤ P.card)
    (he : E ⊆ P.offDiag) (hs : ∀ e ∈ E, TwoSided P A₀ L e)
    (hd : P.card^2 ≤ q*E.card) :
    P.card^2 ≤ 2*q*(doubled P A₀ (radialPrice (12*q) L) E).card := by
  let k := radialPrice (12*q) L
  let U := E.filter fun e => ¬ Broad P A₀ k e.1 e.2
  let V := E.filter fun e => ¬ Broad P A₀ k e.2 e.1
  have ha : 0 < 12*q := by positivity
  have h₁ : 12*q*U.card ≤ 3*P.card^2 :=
    radial_loss hc hA hb ha hh hn ((filter_subset ..).trans he)
      (fun _ h => (hs _ (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
  have h₂ : 12*q*V.card ≤ 3*P.card^2 := by
    rw [←card_image_of_injective V Prod.swap_injective]
    apply radial_loss hc hA hb ha hh hn (L:=L)
    · intro e he'
      obtain ⟨e',hev,rfl⟩ := mem_image.mp he'
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp (he (mem_filter.mp hev).1)
      exact mem_offDiag.mpr ⟨hy,hx,hxy.symm⟩
    · intro e he'
      obtain ⟨e',hev,rfl⟩ := mem_image.mp he'
      exact (hs _ (mem_filter.mp hev).1).2
    intro e he'
    obtain ⟨e',hev,rfl⟩ := mem_image.mp he'
    exact (mem_filter.mp hev).2
  have he' : E ⊆ doubled P A₀ k E ∪ U ∪ V := by
    intro e he'
    by_cases hu : Broad P A₀ k e.1 e.2
    swap
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he',hu⟩))
    by_cases hv : Broad P A₀ k e.2 e.1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he',hu,hv⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨he',hv⟩)
  have h₃ := Nat.mul_le_mul_left q ((card_le_card he').trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _)))
  unfold k at h₃
  linarith only [h₁,h₂,h₃,hd]

def palette (q L : ℕ) := 2*q*(radialPrice (12*q) L+1)^2

theorem color_dense (hd : P.card^2 ≤ 2*q*(doubled P A₀ k E).card) :
    ∃ i j : ℕ, ∃ U ⊆ E, P.card^2 ≤ 2*q*(k+1)^2*U.card ∧ ∀ e ∈ U, Uniform P A₀ k i j e := by
  let V := fun b : ℕ × ℕ => E.filter (Uniform P A₀ k b.1 b.2)
  let R := range (k+1) ×ˢ range (k+1)
  have hr : R.Nonempty := ⟨(k,k),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩
  obtain ⟨b,_,hm⟩ := exists_max_image R (fun b => (V b).card) hr
  refine ⟨b.1,b.2,V b,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have hu : doubled P A₀ k E ⊆ R.biUnion V := by
    intro e he
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨(width P A₀ k e.1 e.2,width P A₀ k e.2 e.1),mem_product.mpr ⟨width_bound P A₀ k e.1 e.2,
      width_bound P A₀ k e.2 e.1⟩,mem_filter.mpr ⟨he,h₁,h₂,rfl,rfl⟩⟩
  have h := (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum hm))
  unfold R at h
  rw [sum_const,smul_eq_mul,card_product,card_range,←sq] at h
  rw [mul_assoc (2*q)]
  exact hd.trans (Nat.mul_le_mul_left _ h)

def extractCost (q L : ℕ) := (2*palette q L)^2

theorem supported_packed (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hb : LineBound P B) (hn : 0 < P.card) (hq : 0 < q) (hh : 18*(12*q)*B ≤ P.card)
    (he : E ⊆ P.offDiag) (hs : ∀ e ∈ E, TwoSided P A₀ L e)
    (hd : P.card^2 ≤ q*E.card) :
    ∃ U ⊆ E, P.card^2 ≤ extractCost q L*U.card ∧ ∃ r : ℝ, 0 < r ∧ Packed U (spread A₀) r := by
  obtain ⟨i,j,U,hU,hU',hu⟩ := color_dense (doubled_dense hc hA hb hn hq hh he hs hd)
  obtain ⟨V,hV,hV',hp⟩ := gather_packed hc hA (hU.trans he) hn hU' hu
  exact ⟨V,hV.trans hU,hV',hp⟩

end Directions.BandGap.Lift.Angles
