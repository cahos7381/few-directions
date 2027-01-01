/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropyWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- All translated rank cells of span `k` units of `w` ranks.
The cells need not fit together to tile the whole empirical law. -/
def slots (M k w : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun i => (i+k)*w ≤ M

def deck (M k w : ℕ) (V : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ slots M k w, V (i*w) (k*w)

def bank (M k w d : ℕ) (V : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ range d, deck M k (2^r*w) V

variable {M k w i u d : ℕ}

theorem slots_iff (hw : 0 < w) : i ∈ slots M k w ↔ (i+k)*w ≤ M := by
  rw [slots,mem_filter,mem_range]
  have h : i+k ≤ (i+k)*w := Nat.le_mul_of_pos_right _ hw
  omega

theorem slots_valid (hi : i ∈ slots M k w) :
    i*w + k*w ≤ M := by
  rw [←Nat.add_mul]
  exact (mem_filter.mp hi).2

theorem in_slots (hi : i ∈ slots M k w) (hu : u ∈ bar (i*w) (k*w)) : u ∈ range M :=
  mem_range.mpr ((mem_bar.mp hu).2.trans_le (slots_valid hi))

theorem deck_nonneg {V : ℕ → ℕ → ℝ}
    (h : ∀ a n, 0 < n → a+n ≤ M → 0 ≤ V a n)
    (hk : 0 < k) (hw : 0 < w) : 0 ≤ deck M k w V :=
  sum_nonneg fun _ hi => h _ _ (Nat.mul_pos hk hw) (slots_valid hi)

theorem slots_split (hw : 0 < w) (hi : i ∈ slots M k (2*w)) :
    2*i ∈ slots M k w ∧ 2*i+k ∈ slots M k w := by
  have ht : (2*i+k+k)*w ≤ M := by
    rw [show 2*i+k+k = (i+k)*2 by omega,Nat.mul_assoc]
    exact (slots_iff (by omega)).mp hi
  exact ⟨(slots_iff hw).mpr ((Nat.mul_le_mul_right w (by omega : 2*i+k ≤ 2*i+k+k)).trans ht),
    (slots_iff hw).mpr ht⟩

/-- At odd dilation distinct cells never share a child, even though their
interiors can overlap. -/
theorem slots_sum (M : ℕ) (hk : Odd k) (hw : 0 < w)
    (V : ℕ → ℝ) (hV : ∀ i ∈ slots M k w, 0 ≤ V i) :
    (∑ i ∈ slots M k (2*w), (V (2*i)+V (2*i+k))) ≤
    ∑ i ∈ slots M k w, V i := by
  let s := slots M k (2*w)
  let f := fun i : ℕ => 2*i
  let g := fun i : ℕ => 2*i+k
  have hf : Set.InjOn f ↑s := by intro a _ b _ h; unfold f at h; omega
  have hg : Set.InjOn g ↑s := by intro a _ b _ h; unfold g at h; omega
  have hd : Disjoint (s.image f) (s.image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,ha⟩ := mem_image.mp hx
    obtain ⟨b,_,hb⟩ := mem_image.mp hy
    have := Nat.odd_iff.mp hk
    unfold f at ha
    unfold g at hb
    omega
  have hs : s.image f ∪ s.image g ⊆ slots M k w := by
    intro x hx
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (slots_split hw hi).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (slots_split hw hi).2
  have hu := sum_le_sum_of_subset_of_nonneg (f:=V) hs (fun i hi _ => hV i hi)
  rw [sum_union hd,sum_image hf,sum_image hg] at hu
  rw [sum_add_distrib]
  exact hu

theorem cost_nonneg (P : ℕ → Prop) {p : ℝ} (hp : 0 < p) (a : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ cost P p a n := loss_nonneg (hits_nonneg ..) (by positivity)

theorem deck_rec (M : ℕ) (hk : Odd k) (hw : 0 < w)
    (P : ℕ → Prop) {p : ℝ} (hp : 0 < p) :
    deck M k (2*w) (sqError P) + 192*deck M k (2*w) (cost P p) ≤
      3/4*deck M k w (sqError P) + 192*deck M k w (cost P p) := by
  have hk' : 0 < k := by have := Nat.odd_iff.mp hk; omega
  let V := fun i => 3/4*sqError P (i*w) (k*w) + 192*cost P p (i*w) (k*w)
  have hV : ∀ i ∈ slots M k w, 0 ≤ V i := fun i _ =>
    add_nonneg (mul_nonneg (by norm_num) (sqError_nonneg ..))
      (mul_nonneg (by norm_num) (cost_nonneg P hp _ (by positivity)))
  simp only [deck,mul_sum,←sum_add_distrib]
  refine le_trans ?_ (slots_sum M hk hw V hV)
  apply sum_le_sum
  intro i _
  unfold V
  rw [show k*(2*w) = k*w+k*w by ring,show i*(2*w)=2*i*w by ring,Nat.add_mul]
  linarith only [pay P hp (2*i*w) (Nat.mul_pos hk' hw)]

theorem bank_rec (M d : ℕ) (hk : Odd k) (hw : 0 < w)
    (P : ℕ → Prop) {p : ℝ} (hp : 0 < p) :
    1/4*bank M k w d (sqError P) + deck M k (2^d*w) (sqError P) +
      192*deck M k (2^d*w) (cost P p) ≤
      deck M k w (sqError P) + 192*deck M k w (cost P p) := by
  induction d with
  | zero => simp [bank]
  | succ d ih =>
    rw [bank,sum_range_succ,pow_succ',Nat.mul_assoc]
    unfold bank at ih
    linarith only [ih,deck_rec M hk (show 0 < 2^d*w by positivity) P hp]

theorem bank_le (M d : ℕ) (hk : Odd k) (hw : 0 < w)
    (P : ℕ → Prop) {p : ℝ} (hp : 0 < p) :
    bank M k w d (sqError P) ≤
      4*(deck M k w (hits P) + 192*deck M k w (cost P p)) := by
  have hk' : 0 < k := by have := Nat.odd_iff.mp hk; omega
  have hu : deck M k w (sqError P) ≤ deck M k w (hits P) :=
    sum_le_sum fun _ _ => sqError_upper ..
  have hn : 0 < 2^d*w := by positivity
  have ha := deck_nonneg (M:=M) (V:=sqError P) (fun _ _ _ _ => sqError_nonneg ..) hk' hn
  have hb := deck_nonneg (M:=M) (V:=cost P p) (fun _ _ h _ => cost_nonneg P hp _ h) hk' hn
  linarith only [ha,hb,hu,bank_rec M d hk hw P hp]

end Directions.BandGap.Lift.Polar
