/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.FanFloor
public import Lift30.CapSharpInterval

/-!
# Matching the sharp counts at every point of a real-ratio interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.CapSharp


open LinearBound Trim Literal
variable {D e n m : ℕ}

theorem strip (hd : 2 ≤ D) (hn : 8*D+4 ≤ n) (hlm : D*n ≤ m) (hr : m ≤ (D+1)*n) (he : e ≤ 1) :
    ∃ (P A : Finset ℂ) (h : ℕ), A.card+2*(D-1)+e=n ∧
      Partners P A (D-1) h m := by
  let k := D-1
  let a := n-2*k-e
  have hk : 1 ≤ k := by unfold k;omega
  have hD : D=k+1 := by unfold k;omega
  have h₁ : a+2*k+e=n := by unfold a;omega
  have hl : base a k ≤ D*n+k := by
    have hs := Nat.mul_le_mul_left (k+1) (show a+a%2 ≤ a+1 by omega)
    have ht := Nat.mul_le_mul_left (k+1) (show a+2*k ≤ n by omega)
    unfold base
    rw [hD]
    linarith only [hs,ht,hk,Nat.zero_le (k^2)]
  have hu : m+4*(k+1) ≤ 2*(k+1)*a := by
    have hs := Nat.mul_le_mul_left D (show 3*n+8 ≤ 4*a by omega)
    have ht := Nat.mul_le_mul_right n hd
    rw [←hD]
    linarith only [hs,ht,hr]
  obtain ⟨P,A,h,hc,g,_⟩ := wide hk (by omega) (hl.trans (Nat.add_le_add_right hlm _)) hu
  exact ⟨P,A,h,by omega,g⟩

theorem strip_gp (hd : 2 ≤ D) (hn : 8*D+4 ≤ n) (hlm : D*n ≤ m) (hr : m ≤ (D+1)*n) :
    ∃ P A, Exact P A n (2*(D-1)) m ∧ LineBound (insert 0 P) 3 ∧
      Marked (insert 0 P) A (n+1) (2*D-1) m := by
  obtain ⟨P,A,_,hc,g⟩ := strip hd hn hlm hr (e:=0) (by decide)
  rw [Nat.add_zero] at hc
  refine ⟨P,A,by have h := g.exact;rwa [hc] at h,g.cap,?_⟩
  have h := g.marked
  rw [hc,show 2*(D-1)+1=2*D-1 by omega] at h
  exact h

theorem strip_cap (hd : 2 ≤ D) (hn : 8*D+4 ≤ n) (hlm : D*n ≤ m) (hr : m ≤ (D+1)*n) :
    ∃ P A, LineBound P 3 ∧ Marked P A n (2*D-1) m ∧
      General (P.erase 0) ∧ codes (P.erase 0) = codes P := by
  obtain ⟨P,A,_,hc,g⟩ := strip hd hn hlm hr (e:=1) le_rfl
  have h := g.marked
  rw [hc,show 2*(D-1)+1=2*D-1 by omega] at h
  exact ⟨_,A,g.cap,h,by rw [erase_insert_eq_erase,erase_eq_of_notMem g.zero];exact g.exact.gen,
    g.centered.invariant.1⟩

theorem floors {C : ℝ} (hc : 2 ≤ C) (hn : 8*⌊C⌋₊+4 ≤ n) :
    (∃ P A, Exact P A n (2*(⌊C⌋₊-1)) ⌊C*n⌋₊) ∧
    ∃ P A, LineBound P 3 ∧ Marked P A n (2*⌊C⌋₊-1) ⌊C*n⌋₊ := by
  have hd : 2 ≤ ⌊C⌋₊ := Nat.le_floor (by norm_num; exact hc)
  have hl : ⌊C⌋₊*n ≤ ⌊C*n⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Nat.cast_nonneg _)
  have hu : ⌊C*n⌋₊ ≤ (⌊C⌋₊+1)*n := by
    have h := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ C) (Nat.cast_nonneg n))
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right
      (Nat.lt_floor_add_one C).le (Nat.cast_nonneg n))
  obtain ⟨P,A,g,_⟩ := strip_gp hd hn hl hu
  obtain ⟨Q,T,b,f,_⟩ := strip_cap hd hn hl hu
  exact ⟨⟨P,A,g⟩,Q,T,b,f⟩

end Directions.BandGap.Lift.CapSharp
