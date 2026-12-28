module

public import Directions.Occupancy.RichUniform

/-!
# Combining explicit bounds and uniform incidence estimates for the size of a convex subset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

theorem tenth_exists (C : ℕ) : ∃ n : ℕ, 5*10^93*C^10 ≤ n^3 :=
  ⟨_,Nat.le_self_pow (by decide : 3 ≠ 0) _⟩

def tenthThreshold (C : ℕ) := Nat.find (tenth_exists C)

theorem tenthThreshold_le {C n : ℕ} : tenthThreshold C ≤ n ↔ 5*10^93*C^10 ≤ n^3 := by
  refine ⟨fun h => (Nat.find_spec (tenth_exists C)).trans (Nat.pow_le_pow_left h _),
    fun h => Nat.find_min' (tenth_exists C) h⟩


open Views.Rich

theorem combined_exists (C : ℕ) :
    ∃ n : ℕ, tenthThreshold C ≤ n ∨ Uniform C n :=
  ⟨_,Or.inl le_rfl⟩

open scoped Classical in
def combinedThreshold (C : ℕ) := Nat.find (combined_exists C)

theorem combinedThreshold_le {C n : ℕ} :
    combinedThreshold C ≤ n ↔ 5*10^93*C^10 ≤ n^3 ∨ Uniform C n := by
  classical
  rw [←tenthThreshold_le]
  refine ⟨fun h => ?_,fun h => Nat.find_min' (combined_exists C) h⟩
  rcases Nat.find_spec (combined_exists C) with h'|h'
  · exact Or.inl (h'.trans h)
  exact Or.inr (h'.mono h)

/-- Uniform power estimates supplement the original three numerical bounds.
For C below 64 the first explicit bound is used without change. -/
def sevenThreshold (C : ℕ) :=
  if C < 64 then Views.budget C else
    min (Views.budget C) (min (Nat.sqrt (8*10^29*C^7)+1) (combinedThreshold C))

variable {n v C : ℕ}

theorem threshold_fourth (C : ℕ) : sevenThreshold C ≤ Views.budget C := by
  unfold sevenThreshold
  split
  · exact le_rfl
  exact min_le_left ..

theorem threshold_base (hc : 0 < C) : 60000000000000*C ≤ sevenThreshold C := by
  have hh : 60000000000000*C ≤ Views.budget C := by
    unfold Views.budget
    exact Nat.mul_le_mul_left _ ((pow_one C).symm.le.trans
      (Nat.pow_le_pow_right hc (show 1 ≤ 4 by decide)))
  unfold sevenThreshold
  split
  · exact hh
  refine le_min hh (le_min (Nat.le_succ_of_le (Nat.le_sqrt'.mpr ?_)) ?_)
  · rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hc (by decide))
  rcases combinedThreshold_le.mp (show combinedThreshold C ≤ combinedThreshold C from le_rfl) with hx|hx
  · by_contra! hn
    apply (Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)).not_ge
    rw [mul_pow]
    exact le_trans (Nat.mul_le_mul (by decide : 60000000000000^3 ≤ 5*10^93)
      (Nat.pow_le_pow_right hc (by decide : 3 ≤ 10))) hx
  exact hx.1

theorem threshold_choice (ht : sevenThreshold C ≤ n) :
    Views.budget C ≤ n ∨ 64 ≤ C ∧ 8*10^29*C^7 < n^2 ∨ 5*10^93*C^10 ≤ n^3 ∨ Uniform C n := by
  unfold sevenThreshold at ht
  split at ht
  · exact Or.inl ht
  rename_i h
  rw [min_le_iff,min_le_iff,combinedThreshold_le] at ht
  exact ht.imp_right fun hn => hn.imp_left fun hh => ⟨by omega,Nat.sqrt_lt'.mp hh⟩


theorem threshold_uniform {s α β c : ℕ} (g' : Input s α β c)
    (he : s+β ≤ 2*s+2*α) (hv : v ≤ n) (hn : 0 < n) (hh : ample s α β c n v) :
    ∃ C : ℕ, 0 < C ∧ sevenThreshold C ≤ n ∧ n ≤ C*v := by
  obtain ⟨C,hc,hr,ha⟩ := g'.uniform he hv hn hh
  refine ⟨C,hc,?_,ha⟩
  unfold sevenThreshold
  split
  next h =>
    have hl := (g'.enough (by decide : 0<1) hn hv (by omega) hh.wide_one).big
    have h₁ : Views.budget C ≤ Views.budget 64 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)
    exact h₁.trans ((by decide : Views.budget 64 ≤ 10^28).trans (hl.trans hv))
  exact (min_le_right ..).trans ((min_le_right ..).trans (combinedThreshold_le.mpr (Or.inr hr)))

theorem threshold_seven (hc : 64 ≤ C) (hn : 8*10^29*C^7 < n^2) (hv : n ≤ C*v+1) :
    Views.budget 3 ≤ n ∧ 7*10^29*n^5 ≤ v^7 := by
  have hl : Views.budget 3 ≤ n := by
    by_contra! h
    have hm := (Nat.mul_le_mul_left (8*10^29) (Nat.pow_le_pow_left hc 7)).trans
      (hn.le.trans (Nat.pow_le_pow_left h.le 2))
    norm_num [Views.budget] at hm
  have hm : 99*n ≤ 100*(C*v) := by
    have hh : 100 ≤ Views.budget 3 := by decide
    omega
  refine ⟨hl,?_⟩
  have hp : 0 < C := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 100^7*C^7)
  have h₁ := Nat.mul_le_mul_right (n^5) hn.le
  have h₂ := Nat.pow_le_pow_left hm 7
  linarith only [h₁,h₂,Nat.zero_le (n^7)]

namespace Views

theorem ratio_interval {A B D : ℕ} (hb : 0 < B)
    (hd : C ≤ D) (h : A*C ≤ B*(C-1))
    (ha : 60000000000000^2*D*B^7 ≤ 10^30*A^7)
    (ht : 10^30*(C-1)^7 ≤ n^2) : budget C ≤ n := by
  by_contra! hn
  have hh := Nat.pow_lt_pow_left hn (show 2 ≠ 0 by decide)
  apply hh.not_ge
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < B^7)
  unfold budget
  calc
    _ = 60000000000000^2*C*B^7*C^7 := by ring
    _ ≤ 60000000000000^2*D*B^7*C^7 := by gcongr
    _ ≤ 10^30*A^7*C^7 := Nat.mul_le_mul_right _ ha
    _ = 10^30*(A*C)^7 := by ring
    _ ≤ 10^30*(B*(C-1))^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 7)
    _ = B^7*(10^30*(C-1)^7) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem from_ratio (hc : 2 ≤ C) (ht : 10^30*(C-1)^7 ≤ n^2) : sevenThreshold C ≤ n := by
  by_cases hs : C < 64
  · apply (threshold_fourth _).trans
    by_cases he : C = 2
    · subst C
      norm_num [budget] at ht ⊢
      by_contra! h
      have := Nat.pow_le_pow_left h.le 2
      omega
    by_cases hm : C ≤ 15
    · exact ratio_interval (A := 2) (B := 3) (by decide) hm (by omega) (by decide) ht
    exact ratio_interval (A := 5) (B := 6) (D := 63) (by decide) (by omega)
      (by omega) (by decide) ht
  rw [sevenThreshold,ite_eq_right hs]
  refine (min_le_right ..).trans ((min_le_left ..).trans (Nat.sqrt_lt'.mpr ?_))
  have h := Nat.pow_le_pow_left (show 63*C ≤ 64*(C-1) by omega) 7
  have hh : 0 < C := by omega
  linarith only [h,ht,show 0 < C^7 by positivity]

end Views

theorem convex_seventh (hv : v ≤ n) (hn : 0 < n) (hh : 10^30*n^5 ≤ v^7) :
    ∃ C : ℕ, 0 < C ∧ sevenThreshold C ≤ n ∧ n ≤ C*v := by
  have hd : 0 < v := by
    by_contra! he
    rw [show v = 0 by omega,zero_pow (show 7 ≠ 0 by decide)] at hh
    exact (by positivity : 0 < 10^30*n^5).not_ge hh
  let C := n/v+1
  have hc : 2 ≤ C := Nat.succ_le_succ (Nat.div_pos hv hd)
  refine ⟨C,by omega,Views.from_ratio hc ?_,
    ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le⟩
  have hC : (C-1)*v ≤ n := by simp [C,Nat.div_mul_le_self]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < v^7)
  calc
    _ = 10^30*((C-1)*v)^7 := by ring
    _ ≤ 10^30*n^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC _)
    _ = n^2*(10^30*n^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

end Directions
