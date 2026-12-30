module

public import Lift30.Background.Rigidity.Escape28LanternWords

/-!
# Additive energy cannot reappear through bounded multiplicities

The limit set P may have arbitrarily many collinear triples. The auxiliary
set p(P) is in general position. The relation `accepts` only compares
their directions up to a bounded dictionary at each difference vector.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

variable {P A : Finset ℂ} {R : ℂ → ℂ → Prop} {p : ℂ → ℂ} {G : ℂ → Finset ℂ}
    {D K C : ℕ}

theorem waste_mono (ha : A ⊆ P) (R : ℂ → ℂ → Prop) : waste A R ≤ waste P R := by
  apply (sum_le_sum (s:=A) (g:=fun x => (dissents P R x).card) _).trans
  · exact sum_le_sum_of_subset ha
  exact fun x _ => card_le_card (filter_subset_filter _ ha)

def energyThreshold (C K : ℕ) := 8*C*bound (4096*(2*C)^10) K+1

def toll (C : ℕ) := 64*(8*C)^2

/-- For fixed C,K and sufficiently many points, either more than a
1/toll C fraction of the ordered pairs are rejected (including equal
endpoints), or the additive energy is strictly below n³/C. -/
theorem energy (hp : General (P.image p)) (hi : Set.InjOn p ↑P) (hg : ∀ w, (G w).card ≤ K)
    (hn : energyThreshold C K ≤ P.card) (hw : toll C*waste P (accepts p G) ≤ P.card^2) :
    C*Dilations.additive P < P.card^3 := by
  by_contra! he
  have hc : 0 < P.card := by unfold energyThreshold at hn; omega
  obtain ⟨Y,hy,hn',hd⟩ := Progressions.extract hc he
  have hu : 0 < 8*C := Nat.pos_of_mul_pos_right (hc.trans_le hn')
  have hs : bound (4096*(2*C)^10) K ≤ Y.card := by
    apply Nat.le_of_mul_le_mul_left _ hu
    unfold energyThreshold at hn
    omega
  have ht := displacement hd (hp.mono (image_mono p hy)) (hi.mono (coe_subset.mpr hy)) hg hs
  have hv := ht.trans_le (Nat.mul_le_mul_left _ (waste_mono hy _))
  have hj := Nat.pow_le_pow_left hn' 2
  rw [mul_pow] at hj
  unfold toll at hw
  linarith only [hw,hj,Nat.mul_lt_mul_of_pos_left hv (pow_pos hu 2)]

end Directions.BandGap.Escape28.Shift
