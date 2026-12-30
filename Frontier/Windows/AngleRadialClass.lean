/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleRadialCount

/-!
# Uniform radial classes at an arbitrary endpoint of a triangle
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {A₀ : ℝ} {E : Finset (ℂ × ℂ)}

def width (P : Finset ℂ) (A : ℝ) (k : ℕ) (x y : ℂ) :=
  (wide P (32*A) x y).card*k/P.card

theorem width_bound (P : Finset ℂ) (A : ℝ) (k : ℕ) (x y : ℂ) :
    width P A k x y ∈ range (k+1) := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  unfold width
  rcases Nat.eq_zero_or_pos P.card with h|h
  · rw [h,Nat.div_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ h
  rw [mul_comm k]
  exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_right _ (card_filter_le ..))

theorem width_le (hx : x ∈ P) (hA : 1 ≤ A₀) (hb : Broad P A₀ k x y)
    (he : width P A₀ k x y = width P A₀ k x p) :
    reach x y ≤ (32*A₀)^2*reach x p := by
  by_contra! h
  let U := wide P (32*A₀) x p
  let V := layer P (32*A₀) x y
  have h₁ : reach x p ≤ reach x y := by
    have h' : 1 ≤ (32*A₀)^2 := by nlinarith
    exact le_trans (le_mul_of_one_le_left (reach_nonneg x p) h') h.le
  have h₂ : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hu := (mem_filter.mp hz).2
    have hv := (mem_filter.mp hz').2.1
    have hh := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 32*A₀)
    linarith only [h,hv,hh]
  have h₃ : U ∪ V ⊆ wide P (32*A₀) x y := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨hz,hh⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hz,hh.trans (mul_le_mul_of_nonneg_left h₁ (by linarith))⟩
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have h₄ := card_le_card h₃
  rw [card_union_of_disjoint h₂] at h₄
  have hh := Nat.mul_le_mul_right k h₄
  rw [add_mul] at hh
  unfold width at he
  have hn : 0 < P.card := card_pos.mpr ⟨x,hx⟩
  have hs := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_of_le he.le)
  rw [Nat.succ_mul] at hs
  have ht := Nat.div_mul_le_self (U.card*k) P.card
  change P.card ≤ V.card*k at hb
  change _ < U.card*k/P.card*P.card+P.card at hs
  omega

theorem narrow_tip (he : E ⊆ P.offDiag)
    (hs : ∀ e ∈ E, (wide P 1 e.1 e.2).card*q < P.card) :
    E.card*q ≤ P.card^2 := by
  have h : E.filter (fun e => e.1 ∈ P) = E := by
    apply filter_true_of_mem
    intro e hh
    exact (mem_offDiag.mp (he hh)).1
  calc
    _ = (∑ x ∈ P, (fan E x).card)*q := by
      unfold fan
      rw [sum_card_fiberwise_eq_card_filter,h]
    _ ≤ ∑ _ ∈ P, P.card := by
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rcases (fan E x).eq_empty_or_nonempty with hh|hh
      · simp [hh]
      obtain ⟨e,he',hm⟩ := exists_max_image _ (fun e => reach e.1 e.2) hh
      have h₁ := hs e (mem_filter.mp he').1
      apply le_trans _ h₁.le
      apply Nat.mul_le_mul_right
      apply card_le_card_of_injOn Prod.snd
      · intro f hf
        have hh' := hm f hf
        rw [show f.1 = e.1 from (mem_filter.mp hf).2.trans (mem_filter.mp he').2.symm] at hh'
        exact mem_filter.mpr ⟨(mem_offDiag.mp (he (mem_filter.mp hf).1)).2.1,by simpa using hh'⟩
      exact fun _ ha _ hb hh => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh
    _ = _ := by rw [sum_const,smul_eq_mul,sq]

def radialCost (q K L : ℕ) := q+q^2*(K*(2*L+1)+1)

theorem narrow_main (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hn : 0 < P.card) (hq : 0 < q)
    (he : ∀ e ∈ E, Short P K e) (hh : ∀ e ∈ E, Support P A₀ L e)
    (hs : ∀ e ∈ E, ¬Broad P A₀ (radialCost q K L) e.1 e.2)
    (ht : ∀ e ∈ E, P.card ≤ (wide P 1 e.1 e.2).card*q) :
    E.card*q ≤ P.card^2 := by
  let k := radialCost q K L
  let f := fun e : ℂ × ℂ => (tiny P (32*A₀) e.1 e.2).card
  have h₁ (e : ℂ × ℂ) (hy : e ∈ E) :
      P.card*k ≤ f e*k*q+P.card*q := by
    have hu := (card_le_card (inner_cover (P:=P) (x:=e.1) (y:=e.2) hA)).trans
      (card_union_le ..)
    have hv : (layer P (32*A₀) e.1 e.2).card*k ≤ P.card := le_of_not_ge (hs e hy)
    calc
      _ ≤ (wide P 1 e.1 e.2).card*q*k := Nat.mul_le_mul_right _ (ht e hy)
      _ ≤ (f e+(layer P (32*A₀) e.1 e.2).card)*q*k := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
      _ = f e*k*q + (layer P (32*A₀) e.1 e.2).card*k*q := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _
  have h₂ := sum_le_sum h₁
  rw [sum_const,sum_add_distrib,←sum_mul,←sum_mul,sum_const,smul_eq_mul,smul_eq_mul] at h₂
  have h₃ : (∑ e ∈ E, f e)*k ≤ K*(2*L+1)*P.card^3 := loans_total hc hA he hh hs
  have h₄ := h₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₃) _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card*q*(K*(2*L+1)+1) by positivity)
  unfold k radialCost at h₄
  linarith only [h₄,mul_nonneg (pow_nonneg (Nat.zero_le P.card) 3) hq.le]

theorem narrow (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hn : 0 < P.card) (hq : 0 < q)
    (he : ∀ e ∈ E, Short P K e) (hh : ∀ e ∈ E, Support P A₀ L e)
    (hs : ∀ e ∈ E, ¬Broad P A₀ (radialCost q K L) e.1 e.2) :
    E.card*q ≤ 2*P.card^2 := by
  let W := fun e : ℂ × ℂ => P.card ≤ (wide P 1 e.1 e.2).card*q
  have h₁ := narrow_main (E:=E.filter W) hc hA hn hq
    (fun e h => he _ (mem_filter.mp h).1) (fun e h => hh _ (mem_filter.mp h).1)
    (fun e h => hs _ (mem_filter.mp h).1) (fun e h => (mem_filter.mp h).2)
  have h₂ := narrow_tip (E:=E.filter fun e => ¬W e) (P:=P) (q:=q)
    (fun _ h => (he _ (mem_filter.mp h).1).1) (fun e h => lt_of_not_ge (mem_filter.mp h).2)
  rw [←card_filter_add_card_filter_not W (s:=E),add_mul]
  omega

end Directions.BandGap.Lift.Angles
