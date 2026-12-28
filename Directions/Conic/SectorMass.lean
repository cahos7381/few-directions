module

public import Directions.Conic.SectorDensity

/-!
# The eleven-sevenths threshold using many conics
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers
variable {P A B X : Finset ℂ} {i j r u D N : ℕ} {x y : ℂ}

def baseline : ℕ := (128*32768)^9
def ceiling : ℕ := 2^7*baseline
def Rcost7 : ℕ := (768*factor 96*mult)^7*ceiling

/-- A highly nonoptimal but effective cutoff. -/
def threshold : ℕ :=
  1152000000 + 10^27*mult^11*2^5 + (128*32768^3)^7 +
    (linearLimit 6 4 (budget 96)+1)^7 + (loadFactor*mult)^7*ceiling

theorem threshold_parts {a b c d e n : ℕ} (h : a+b+c+d+e ≤ n) :
    a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ e ≤ n := by omega

theorem seventh {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, baseline*n^3 ≤ r^7 ∧ r^7 ≤ ceiling*n^3 := by
  have h : ∃ r : ℕ, baseline*n^3 ≤ r^7 :=
    ⟨_,Nat.le_self_pow (by decide : 7 ≠ 0) _⟩
  let r := Nat.find h
  have hr : baseline*n^3 ≤ r^7 := Nat.find_spec h
  have h₀ : 1 ≤ r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    exact (show 1^7 ≤ baseline by decide).trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)).trans hr)
  refine ⟨r,hr,?_⟩
  have hmin : (r-1)^7 < baseline*n^3 :=
    Nat.lt_of_not_ge (Nat.find_min h (show r-1 < r by omega))
  calc
    _ ≤ (2*(r-1))^7 := Nat.pow_le_pow_left (by
      by_cases he : r = 1
      · rw [he,one_pow] at hr
        have hh := Nat.le_mul_of_pos_right baseline (Nat.pow_pos (n := 3) hn)
        exact False.elim ((show 1 < baseline by decide).not_ge (hh.trans hr))
      omega) _
    _ = 2^7*(r-1)^7 := mul_pow _ _ _
    _ ≤ 2^7*(baseline*n^3) := Nat.mul_le_mul_left _ hmin.le
    _ = _ := by unfold ceiling;ring

theorem seventh_ready {n T : ℕ} (hn : threshold ≤ n)
    (hk : Rcost7*T^7 ≤ n^11) :
    ∃ r, Adequate 9 1 5 32768 n r ∧ loadFactor*(mult*r) ≤ n ∧
      linearLimit 6 4 (budget 96) < 6*(factor 96*(mult*r)) ∧
      768*T*(factor 96*(mult*r)) ≤ n*n := by
  obtain ⟨h₁,_,h₂,h₃,h₄⟩ := threshold_parts hn
  have h₀ : 0 < n := (show 0 < 1152000000 by decide).trans_le h₁
  obtain ⟨r,hr,hr'⟩ := seventh h₀
  have hbase : n ≤ r^7 := (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < baseline by decide)).trans hr)
  have hsize : 128*32768^3 ≤ r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    exact h₂.trans hbase
  have hlim : linearLimit 6 4 (budget 96)+1 ≤ r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    exact h₃.trans hbase
  refine ⟨r,⟨hsize,?_⟩,?_,?_,?_⟩
  · change baseline*n^5 ≤ r^7*n^2
    exact (show baseline*n^5 = baseline*n^3*n^2 by ring).le.trans (Nat.mul_le_mul_right _ hr)
  · have hh : (loadFactor*mult)^7*ceiling ≤ n := h₄
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    calc
      _ = (loadFactor*mult)^7*r^7 := by rw [← mul_assoc,mul_pow]
      _ ≤ (loadFactor*mult)^7*(ceiling*n^3) := Nat.mul_le_mul_left _ hr'
      _ ≤ n*n^3 := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hh
      _ = n^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right h₀ (by decide)
  · have hd : 0 < mult := by unfold mult loadFactor factor budget;positivity
    have hf : 0 < factor 96 := by unfold factor budget;positivity
    exact lt_of_lt_of_le hlim ((Nat.le_mul_of_pos_left r hd).trans
      ((Nat.le_mul_of_pos_left _ hf).trans (Nat.le_mul_of_pos_left _ (by decide))))
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  calc
    _ = ((768*factor 96*mult)^7*T^7)*r^7 := by ring
    _ ≤ ((768*factor 96*mult)^7*T^7)*(ceiling*n^3) := Nat.mul_le_mul_left _ hr'
    _ = (Rcost7*T^7)*n^3 := by unfold Rcost7;ring
    _ ≤ n^11*n^3 := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

theorem turn_principal_eleven (hp : Regular P) (hn : threshold ≤ P.card)
    (hk : Rcost7*(turns P).card^7 ≤ P.card^11) (hm : (lines P).card ≤ 2*P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2 ∧
      ∀ B ⊆ P, OnConic B → 6 < B.card → B ⊆ X := by
  obtain ⟨r,ha,hs,hl,ht⟩ := seventh_ready hn hk
  obtain ⟨X,hX,hc⟩ := large_curve hp ha hs hm hl ht
  obtain ⟨h₁,h₂,_,_,_⟩ := threshold_parts hn
  have hd : 0 < mult := by unfold mult loadFactor factor budget;positivity
  have h₃ : 3*mult ≤ 1024*mult^3 := by
    have he := Nat.le_self_pow (by decide : 3 ≠ 0) mult
    omega
  have he : P.card < 1024*mult^3*X.card := lt_of_le_of_lt (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)) (hc.trans_le (Nat.mul_le_mul_right _ h₃))
  exact principal hp.gen hd (by decide : 2 ≤ 2) h₂ h₁ hm hX.sub hX.conic he

/-- Under the sharp strict direction condition, the total number of changes
of side must exceed a constant times n^(11/7) in every large counterexample. -/
theorem turn_rigid_eleven (hp : Regular P) (hn : threshold ≤ P.card)
    (hk : Rcost7*(turns P).card^7 ≤ P.card^11)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := by
  obtain ⟨A,ha,hq,he,-⟩ := turn_principal_eleven hp hn hk (by omega)
  have h₁ : 1152000000 ≤ P.card := (threshold_parts hn).1
  apply Wiring.polygon_of_ellipse hp.gen _ (by omega) hm
  apply Corners.conic_rigid hp.gen ha (by omega) hq (by omega)
  nlinarith [show P.card ≤ 3*(2*A.card-(lines P).card) by omega]

end Directions.Wiring.Sectors
