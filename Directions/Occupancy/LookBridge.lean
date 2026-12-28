module

public import Directions.Occupancy.LookThreshold
public import Directions.Occupancy.TenthRatio
public import Directions.Occupancy.LookHalf
public import Directions.Occupancy.ViewThreshold

/-!
# The sublinear inverse theorem from explicit or uniform incidence estimates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

theorem fourth {n v : ℕ} (hv : v ≤ n) (hn : 0 < n) (hh : 10^15*n^3 ≤ v^4) :
    ∃ C : ℕ, 0 < C ∧ budget C ≤ n ∧ n ≤ C*v := by
  have hd : 0 < v := by
    by_contra! he
    rw [show v = 0 by omega,zero_pow (by decide : 4 ≠ 0)] at hh
    exact (by positivity : 0 < 10^15*n^3).not_ge hh
  let C := n/v+1
  have hc : 0 < C := Nat.succ_pos _
  refine ⟨C,hc,?_,(Nat.div_lt_iff_lt_mul hd).mp (by unfold C;omega) |>.le⟩
  have hC : C*v ≤ 2*n := by
    unfold C
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self n v
    omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < v^4)
  unfold budget
  calc
    _ = 60000000000000 * (C*v)^4 := by ring
    _ ≤ 60000000000000 * (2*n)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC _)
    _ = (60000000000000 * 2^4) * n^4 := by ring
    _ ≤ 10^15 * n^4 := Nat.mul_le_mul_right _ (by decide)
    _ = n * (10^15 * n^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

variable {C : ℕ} {P V : Finset ℂ}

theorem improved (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hg : General P)
    (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C*V.card+1) :
    ∃ F : PlaneMap, Alternatives (P.image F) := by
  rcases threshold_choice hn with h|h
  · exact alternatives hc h hg hm hs hv ha
  obtain ⟨hl,A,hA,he,h⟩ : budget 3 ≤ P.card ∧
      ∃ A ⊆ P, OnConic A ∧ 2*P.card ≤ 3*A.card := by
    rcases h with ⟨h₁,h₂⟩|h₃
    · obtain ⟨hl,hh⟩ := threshold_seven h₁ h₂ ha
      have hb := large (by decide : 0 < 3) hl
      exact ⟨hl,two_thirds (by omega) hm hs hv hh⟩
    rcases h₃ with h₃|h₄
    · obtain ⟨hl,hh⟩ := threshold_tenth hc h₃ ha
      have hb := large (by decide : 0 < 3) hl
      exact ⟨hl,two_thirds_linear_tenth (by decide : 0 < 1) (by omega)
        (by simpa using hm) hs hv (by simpa using hh)⟩
    exact h₄.majority hm hs hv ha
  have hb := large (by decide : 0 < 3) hl
  obtain ⟨W,hw,hw',hw''⟩ := half_conic (hg.mono hA) (by omega) he
  exact alternatives (by decide : 0 < 3) hl hg hm (hw.trans hA) hw'' (by omega)

end Views

end Directions
