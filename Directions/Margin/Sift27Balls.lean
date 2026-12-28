module

public import Directions.Margin.Sift27Labels

/-!
# Inner balls, expanded code balls and total boundary loss
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}

def innerBall (D : Finset ℂ) (t : ℂ → ℝ) (d : ℂ) := node D (t d) d
def outerBall (D : Finset ℂ) (q : ℝ) (t : ℂ → ℝ) (d : ℂ) := node D (t d/q) d
def busy (D T : Finset ℂ) (t : ℂ → ℝ) := T.biUnion (innerBall D t)
def waste (D T : Finset ℂ) (q : ℝ) (t : ℂ → ℝ) :=
    T.biUnion fun d => outerBall D q t d \ innerBall D t d

theorem Packing.sub (h : Packing D T a q t) : T ⊆ D := fun _ hd => (h.good _ hd).mem

theorem Packing.disjoint (h : Packing D T a q t) :
    (T : Set ℂ).PairwiseDisjoint (innerBall D t) := by
  intro d hd e he hne
  apply disjoint_left.mpr
  intro x hx hy
  have h₁ := (mem_node.mp hx).2
  have h₂ := (mem_node.mp hy).2
  rw [dist_comm] at h₂
  exact (h.sep _ hd _ he hne).not_ge ((dist_triangle d x e).trans (add_le_add h₁ h₂))

theorem busy_sub (D T : Finset ℂ) (t : ℂ → ℝ) : busy D T t ⊆ D := by
  intro x hx
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
  exact (mem_node.mp hd).1

theorem Packing.busy_card (h : Packing D T a q t) :
    (busy D T t).card = ∑ d ∈ T, (innerBall D t d).card :=
  card_biUnion h.disjoint

theorem Packing.center (h : Packing D T a q t) : T ⊆ busy D T t := by
  intro d hd
  exact mem_biUnion.mpr ⟨d,hd,mem_node.mpr ⟨h.sub hd,by simpa using (h.pos d hd).le⟩⟩

theorem Packing.inner_outer (h : Packing D T a q t) (hq : 0 < q) (hu : q ≤ 1) (hd : d ∈ T) :
    innerBall D t d ⊆ outerBall D q t d := by
  exact node_mono D d ((le_div_iff₀ hq).mpr (mul_le_of_le_one_right (h.pos _ hd).le hu))

theorem Packing.total (h : Packing D T a q t) :
    (∑ d ∈ T, ((outerBall D q t d).card : ℝ)) ≤
      (1 + (a:ℝ)⁻¹) * (busy D T t).card := by
  rw [h.busy_card,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun d hd => (h.good d hd).grow

theorem Packing.waste (h : Packing D T a q t) (hq : 0 < q) (hu : q ≤ 1) :
    ((waste D T q t).card : ℝ) ≤ (a:ℝ)⁻¹ * D.card := by
  have hw : (Sift.waste D T q t).card ≤
      ∑ d ∈ T, (outerBall D q t d \ innerBall D t d).card := card_biUnion_le
  have hw' : ((Sift.waste D T q t).card : ℝ) ≤
      ∑ d ∈ T, ((outerBall D q t d).card - ((innerBall D t d).card : ℝ)) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hw
    rw [Nat.cast_sum] at hh
    refine hh.trans_eq (sum_congr rfl fun d hd => ?_)
    have hi := h.inner_outer hq hu hd
    rw [card_sdiff_of_subset hi,Nat.cast_sub (card_le_card hi)]
  have he : (∑ d ∈ T, ((innerBall D t d).card : ℝ)) = (busy D T t).card := by
    rw [h.busy_card,Nat.cast_sum]
  rw [sum_sub_distrib,he] at hw'
  have hl := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (busy_sub D T t)) : ((busy D T t).card:ℝ) ≤ D.card)
    (by positivity : 0 ≤ (a:ℝ)⁻¹)
  linarith [h.total]

end Directions.BandGap.Sift
