/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichSurvivors

/-!
# Readback assumptions for a simultaneous-crossing row
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

def Plots (g : ℤ → ℤ → ℤ) :=
  ∀ K L : ℕ, ∀ᶠ n in atTop, ∃ (Q F : ℤ → ℂ) (J : ℕ),
    Set.InjOn Q (Tail.axis n) ∧ Reads (Tail.axis n) Q F g ∧
    LineBound ((Tail.axis n).image Q) J ∧ K*J < 2*n+1 ∧ Free ((Tail.axis n).image Q) (tests L)

structure LiftRow (g : ℤ → ℤ → ℤ) (v u τ z c : ℤ → ℝ) : Prop where
  inj : Injective v
  first : UnitGrowth u
  second : UnitGrowth τ
  hit : ∀ i j, i ≠ j → u j-u i = τ (g i j)*(v j-v i)
  heights : ∀ i j, i ≠ j → z j-z i = c (g i j)*(v j-v i)
  bounded : ∃ M : ℝ, ∀ i, |z i| ≤ M
  regular : Regular τ c
  plots : Plots g

theorem LiftRow.ray_eq (h : LiftRow g v u τ z c) (hne : i ≠ j) :
    Incidence.ray (marks v z i) (marks v z j) = c (g i j) :=
  (div_eq_iff (sub_ne_zero.mpr (h.inj.ne hne.symm))).mpr (h.heights i j hne)



theorem LiftRow.chord (h : LiftRow g v u τ z c) (hp : Set.InjOn Q (Tail.axis N)) (hi : i ∈ Tail.axis N)
    (hj : j ∈ Tail.axis N) (hne : i ≠ j) :
    Chord (Incidence.coords v u z N Q) (Q i) (Q j) (tag τ c (g i j)) := by
  have hi' : Incidence.translate Q N (Q i) = i := hp.leftInvOn_invFunOn hi
  have hj' : Incidence.translate Q N (Q j) = j := hp.leftInvOn_invFunOn hj
  constructor <;> simp only [Incidence.coords,tag,comp_apply,hi',hj']
  · exact h.inj.ne hne.symm
  · exact h.hit _ _ hne
  exact h.heights _ _ hne



def Outer (g : ℤ → ℤ → ℤ) (v z c : ℤ → ℝ) (δ : ℝ) (n N C : ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ Tail.axis n → j ∈ Tail.axis n →
    Incidence.gap δ (marks v z i) (marks v z j) → g i j ∈ Tail.axis N ∧ |c (g i j)| ≤ C

theorem LiftRow.scope (h : LiftRow g v u τ z c) (hδ : 0 < δ) :
    ∃ W C : ℕ, 0 < W ∧ ∀ᶠ n in atTop, Outer g v z c δ n (W*n) C := by
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨p,hp,_⟩ := h.first.bounds
  obtain ⟨q,_,hq⟩ := h.second.bounds
  obtain ⟨C,hC⟩ := exists_nat_gt ((M+M)/δ)
  obtain ⟨W,hW⟩ := exists_nat_gt (2*(6/δ)+1)
  have hwp : 0 < (W:ℝ) := lt_trans (by positivity) hW
  refine ⟨W,C,by exact_mod_cast hwp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q)] with n hp' hq' i j hi hj hgap
  have hne := apart hδ hgap
  have hd : δ < |v j-v i| := hgap
  constructor
  · apply in_axis
    have hu : |u j| + |u i| ≤ 6*n := by
      linarith only [hp i,hp j,axis_bound hi,axis_bound hj,hp']
    have ht := ratio_bound (h.hit _ _ hne) hd hδ
    calc
      _ ≤ 2*|τ (g i j)| + q := hq _
      _ ≤ 2*(6*n/δ)+(n:ℝ) := by gcongr; exact ht.trans (by gcongr)
      _ = (2*(6/δ)+1)*n := by ring
      _ ≤ (↑(W*n):ℝ) := by rw [Nat.cast_mul];gcongr
  refine (ratio_bound (h.heights _ _ hne) hd hδ).trans (le_trans ?_ hC.le)
  exact div_le_div_of_nonneg_right (add_le_add (hM j) (hM i)) hδ.le

end Directions.BandGap.Lift.Rich
