/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.PowerMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

/-- Every subfamily occupying at least a 1/J proportion contains a line
with as many as the k-th root of the size of the original set. -/
def DenseLines (P : Finset ℂ) (k J : ℕ) : Prop :=
  ∀ Y ⊆ P, P.card ≤ J*Y.card → ∃ X ⊆ Y, Collinear ℝ (X : Set ℂ) ∧ P.card ≤ X.card^k

variable {P : Finset ℂ} {D J k : ℕ}

theorem dense_gap (hd : 1 ≤ D) (hj : 1 ≤ J) :
    ∃ k N : ℕ, 0 < k ∧ ∀ P : Finset ℂ, N ≤ P.card →
      (slopes P).card + 30*D^2+1 < (D+1)*P.card+7*D →
        (∃ X, Trace P X D) ∨ DenseLines P k J := by
  let E := (D+1)*J
  have hE : 2 ≤ E := by
    exact le_trans (by omega : 2 ≤ D+1) (Nat.le_mul_of_pos_right _ hj)
  obtain ⟨k,M,hk,hM⟩ := power_chief hE
  obtain ⟨T,hT⟩ := linear_chief.dense (by omega : 2 ≤ D+1) (by omega : 0 < 2*J)
  let L := M+4*E+J^k+1
  refine ⟨k+1,T+9000000*(D+1)^7+J*L,by omega,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  have hD : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hp : (lines P).card ≤ (D+1)*P.card := by omega
  by_cases ha : ArbitraryChief P (D+1)
  · obtain ⟨F,f,A,g⟩ := ha.principal_gap hd (by omega) hm
    exact Or.inl ⟨_,trace_of_normal hd g⟩
  right
  intro Y hy hc
  have hl : L ≤ Y.card := Nat.le_of_mul_le_mul_left (by omega : J*L ≤ J*Y.card) hj
  unfold L at hl
  have hm' : (lines Y).card ≤ E*Y.card := by
    have h₀ : (lines Y).card ≤ (lines P).card := by
      rw [card_lines,card_lines]
      exact card_le_card (codes_mono hy)
    unfold E
    rw [mul_assoc]
    exact h₀.trans (hp.trans (Nat.mul_le_mul_left _ hc))
  rcases hM Y (by omega) hm' with ⟨X,hx,hg,_,hs,_⟩ | ⟨X,hx,hg,hs⟩
  · apply False.elim
    apply ha
    apply hT P (by omega) hp X (hx.trans hy) hg
    rw [mul_comm 2 J,mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ (by omega))
  have hx' : J ≤ X.card := le_of_not_gt fun h => by
    have := hs.trans (Nat.pow_le_pow_left h.le k)
    omega
  exact ⟨X,hx,hg,hc.trans ((Nat.mul_le_mul hx' hs).trans_eq (pow_succ' X.card k).symm)⟩

/-- A disjoint family of collinear subsets covering all but a 1/J proportion.
Disjointness here is a statement about the point subsets. -/
structure Packing (P : Finset ℂ) (G : Finset (Finset ℂ)) (k J : ℕ) : Prop where
  disjoint : (G : Set (Finset ℂ)).PairwiseDisjoint id
  blocks : ∀ X ∈ G, X ⊆ P ∧ Collinear ℝ (X : Set ℂ) ∧ P.card ≤ X.card^k
  rest : J*(P \ G.biUnion id).card < P.card

theorem DenseLines.pack (h : DenseLines P k J) (hp : 0 < P.card) (hk : 0 < k) :
    ∃ G, Packing P G k J := by
  let good := fun G : Finset (Finset ℂ) =>
    (G : Set (Finset ℂ)).PairwiseDisjoint id ∧
      ∀ X ∈ G, Collinear ℝ (X : Set ℂ) ∧ P.card ≤ X.card^k
  let H := P.powerset.powerset.filter good
  obtain ⟨G,hG,hM⟩ := exists_max_image H (fun T => (T.biUnion id).card) ⟨∅,by simp [H,good]⟩
  obtain ⟨hG,hd,hb⟩ := mem_filter.mp hG
  have hsub (X) (hX : X ∈ G) : X ⊆ P := mem_powerset.mp (mem_powerset.mp hG hX)
  refine ⟨G,hd,fun X hX => ⟨hsub X hX,hb X hX⟩,?_⟩
  by_contra! he
  obtain ⟨X,hX,hc,hl⟩ := h _ sdiff_subset he
  have hh : Disjoint X (G.biUnion id) := Disjoint.mono_left hX sdiff_disjoint
  have hi : insert X G ∈ H := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
      (mem_powerset.mpr (hX.trans sdiff_subset)) (mem_powerset.mp hG)),?_,?_⟩
    · rw [coe_insert]
      exact hd.insert fun Y hy _ => hh.mono_right fun z hz => mem_biUnion.mpr ⟨Y,hy,hz⟩
    intro Y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨hc,hl⟩
    exact hb _ hy
  have hi' := hM _ hi
  rw [biUnion_insert,id_eq,card_union_of_disjoint hh] at hi'
  rw [show X.card = 0 by omega,zero_pow hk.ne'] at hl
  omega

theorem DenseLines.long (h : DenseLines P k J) (hj : 1 ≤ J) : LongLine P k :=
  h P (Subset.refl _) (Nat.le_mul_of_pos_left _ hj)

/-- Uniform in the direction ratio over each strip, with a threshold
depending on the distance to the right endpoint. -/
theorem dense_alternative (hd : 1 ≤ D) (hj : 1 ≤ J) :
    ∃ k : ℕ, 0 < k ∧ ∀ C : ℝ, C < D+1 →
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ((∃ X, Trace P X D) ∧ LineBound P (2*D+1)) ∨
        (¬LineBound P (2*D+1) ∧ DenseLines P k J ∧ ∃ G, Packing P G k J) := by
  obtain ⟨k,M,hk,hM⟩ := dense_gap hd hj
  refine ⟨k,hk,?_⟩
  intro C hc
  obtain ⟨T,hT⟩ := exists_nat_gt ((30*(D:ℝ)^2+1)/(D+1-C))
  refine ⟨M+T+(2*D+1)^k+1,?_⟩
  intro P hn hm
  have h₁ := (div_lt_iff₀ (show 0<(D:ℝ)+1-C by linarith)).mp
    (hT.trans_le (Nat.cast_le.mpr (show T ≤ P.card by omega)))
  have h₂ : (slopes P).card + 30*D^2+1 < (D+1)*P.card := by
    exact_mod_cast (show ((slopes P).card:ℝ)+30*(D:ℝ)^2+1 < (D+1)*P.card by linarith)
  rcases hM P (by omega) (by omega) with ⟨X,g⟩|h
  · exact Or.inl ⟨⟨X,g⟩,g.lines hd⟩
  refine Or.inr ⟨?_,h,h.pack (by omega) hk⟩
  intro hb
  obtain ⟨Y,hy,hY,hc⟩ := h.long hj
  have := hc.trans (Nat.pow_le_pow_left (hb Y hy hY) k)
  omega

theorem density (hd : 1 ≤ D) {η : ℝ} (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, C < D+1 →
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card → ¬LineBound P (2*D+1) →
      ∀ Y ⊆ P, η*P.card ≤ (Y.card:ℝ) →
        ∃ X ⊆ Y, Collinear ℝ (X : Set ℂ) ∧ (P.card:ℝ)^δ ≤ X.card := by
  obtain ⟨J,hj⟩ := exists_nat_gt (1/η)
  have hj' : 1 ≤ J := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (by positivity) hj))
  obtain ⟨k,hk,h⟩ := dense_alternative hd hj'
  refine ⟨(k:ℝ)⁻¹,by positivity,?_⟩
  intro C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N,?_⟩
  intro P hn hm hb Y hy hY
  have ht : P.card ≤ J*Y.card := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hj).le (Nat.cast_nonneg P.card)
    have h₂ := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg J)
    rw [one_mul,mul_assoc] at h₁
    exact_mod_cast h₁.trans h₂
  rcases hN P hn hm with h|h
  · exact (hb h.2).elim
  obtain ⟨X,hX,hx,hl⟩ := h.2.1 Y hy ht
  exact ⟨X,hX,hx,root_card hk hl⟩

end Directions.BandGap.Lift.Power
