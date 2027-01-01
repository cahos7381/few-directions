/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichLaw

/-!
# Rigidity restricted to a bounded selection of marks

Derived from the corresponding simultaneous-crossing lemma of Few Directions 0.4.0.
The change is that a common bound on the heights is needed only at the four
clusters of witnesses. Marks at other particles are unrestricted.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich.Bands

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ} {Γ : Set ℤ}

structure BandRow (Γ : Set ℤ) (g : ℤ → ℤ → ℤ) (v u τ z c : ℤ → ℝ) : Prop where
  inj : Injective v
  first : UnitGrowth u
  second : UnitGrowth τ
  hit : ∀ i j, i ≠ j → u j-u i = τ (g i j)*(v j-v i)
  heights : ∀ i j, i ∈ Γ → j ∈ Γ → i ≠ j → z j-z i = c (g i j)*(v j-v i)
  bounded : ∃ M : ℝ, ∀ i ∈ Γ, |z i| ≤ M
  regular : Regular τ c
  plots : Plots g

theorem BandRow.ray_eq (h : BandRow Γ g v u τ z c) (ti : i ∈ Γ) (tj : j ∈ Γ) (hne : i ≠ j) :
    Incidence.ray (marks v z i) (marks v z j) = c (g i j) :=
  (div_eq_iff (sub_ne_zero.mpr (h.inj.ne hne.symm))).mpr (h.heights i j ti tj hne)



theorem BandRow.chord (h : BandRow Γ g v u τ z c) (hp : Set.InjOn Q (Tail.axis N)) (hi : i ∈ Tail.axis N)
    (hj : j ∈ Tail.axis N) (ti : i ∈ Γ) (tj : j ∈ Γ) (hne : i ≠ j) :
    Chord (Incidence.coords v u z N Q) (Q i) (Q j) (tag τ c (g i j)) := by
  have hi' : Incidence.translate Q N (Q i) = i := hp.leftInvOn_invFunOn hi
  have hj' : Incidence.translate Q N (Q j) = j := hp.leftInvOn_invFunOn hj
  constructor <;> simp only [Incidence.coords,tag,comp_apply,hi',hj']
  · exact h.inj.ne hne.symm
  · exact h.hit _ _ hne
  exact h.heights _ _ ti tj hne



def BandScope (Γ : Set ℤ) (g : ℤ → ℤ → ℤ) (v z c : ℤ → ℝ) (δ : ℝ) (n N C : ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ Tail.axis n → j ∈ Tail.axis n → i ∈ Γ → j ∈ Γ →
    Incidence.gap δ (marks v z i) (marks v z j) → g i j ∈ Tail.axis N ∧ |c (g i j)| ≤ C

theorem BandRow.scope (h : BandRow Γ g v u τ z c) (hδ : 0 < δ) :
    ∃ W C : ℕ, 0 < W ∧ ∀ᶠ n in atTop, BandScope Γ g v z c δ n (W*n) C := by
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨p,hp,_⟩ := h.first.bounds
  obtain ⟨q,_,hq⟩ := h.second.bounds
  obtain ⟨C,hC⟩ := exists_nat_gt ((M+M)/δ)
  obtain ⟨W,hW⟩ := exists_nat_gt (2*(6/δ)+1)
  have hwp : 0 < (W:ℝ) := lt_trans (by positivity) hW
  refine ⟨W,C,by exact_mod_cast hwp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q)] with n hp' hq' i j hi hj ti tj hgap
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
  refine (ratio_bound (h.heights _ _ ti tj hne) hd hδ).trans (le_trans ?_ hC.le)
  exact div_le_div_of_nonneg_right (add_le_add (hM j tj) (hM i ti)) hδ.le

def MarkedStars (Γ : Set ℤ) (v z : ℤ → ℝ) (δ : ℝ) (n m : ℕ) : Prop :=
  ∃ X U Y Z, Cluster n m X ∧ Cluster n m U ∧
    Cluster n m Y ∧ Cluster n m Z ∧
    (∀ i ∈ X, i ∈ Γ) ∧ (∀ i ∈ U, i ∈ Γ) ∧ (∀ i ∈ Y, i ∈ Γ) ∧ (∀ i ∈ Z, i ∈ Γ) ∧
    ∀ a ∈ X, ∀ b ∈ U, ∀ d ∈ Y, ∀ e ∈ Z,
      Fan δ (marks v z a) (marks v z b) (marks v z d) (marks v z e)

end Directions.BandGap.Lift.Rich.Bands
