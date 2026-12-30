/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapOrdered
public import Lift30.Incidence.CapObservation
public import Mathlib.Tactic.Choose

/-!
# Disjoint blocks with a nondegenerate triangle and short visible spans
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Views.Spread

namespace OrderedCross

variable {A Y : Finset ℂ} {B D r i j : ℕ} {t : ℂ → ℂ → ℕ}
    {f : ℕ → ℂ} {x y : ℂ} {k : ℕ → ℕ}

def len (B : ℕ) := B+3

def count (B r : ℕ) := r / len B

def width (B D : ℕ) := 4*D*len B+1

def budget (B D : ℕ) := 4*len B+D*width B D^2+2

theorem len_pos (B : ℕ) : 0 < len B := by unfold len;omega

theorem budget_pos (B D : ℕ) : 2 ≤ budget B D := by unfold budget;omega

theorem count_le (B r : ℕ) : count B r ≤ r := Nat.div_le_self _ _

theorem count_pos (hr : len B ≤ r) : 0 < count B r := Nat.div_pos hr (len_pos _)

theorem recover (hr : len B ≤ r) : r ≤ 2*len B*count B r := by
  have hp := len_pos B
  have hu := (Nat.div_lt_iff_lt_mul hp).mp (show r/len B < count B r+1 from Nat.lt_succ_self _)
  have hl : len B ≤ count B r*len B := Nat.le_mul_of_pos_left _ (count_pos hr)
  rw [add_mul,one_mul] at hu
  rw [mul_assoc,mul_comm (len B)]
  omega

theorem room (hi : i < count B r) : len B*(i+1) ≤ r := by
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (len_pos _)).mp hi

/-- First two points are fixed, the third is selected inside the same block. -/
structure Blocks (B r : ℕ) (f : ℕ → ℂ) (k : ℕ → ℕ) : Prop where
  lower : ∀ i, i < count B r → len B*i+1 < k i
  upper : ∀ i, i < count B r → k i < len B*(i+1)
  turn : ∀ i, i < count B r → Directions.turn (f (len B*i)) (f (len B*i+1)) (f (k i)) ≠ 0

theorem blocks (h : OrderedCross A Y B D r t f) : ∃ k, Blocks B r f k := by
  have he (i) (hi : i < count B r) : ∃ j, len B*i+1 < j ∧ j < len B*(i+1) ∧
      turn (f (len B*i)) (f (len B*i+1)) (f j) ≠ 0 := by
    let Z := Ico (len B*i) (len B*(i+1))
    have hz : Z ⊆ range r :=
      fun _ hj => mem_range.mpr ((mem_Ico.mp hj).2.trans_le (room hi))
    have hy : Z.image f ⊆ A ∪ Y := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_union_right _ (h.mem _ (mem_range.mp (hz hj)))
    have hc : B < (Z.image f).card := by
      rw [card_image_of_injOn (h.inj.mono (coe_subset.mpr hz))]
      simp only [Z,Nat.card_Ico,mul_add,mul_one,Nat.add_sub_cancel_left]
      unfold len
      omega
    have hl : len B*i+1 < r := by
      have := room hi
      rw [mul_add,mul_one] at this
      have : 2 < len B := by unfold len;omega
      omega
    have ha := h.ordered (Nat.lt_succ_self _) hl
    obtain ⟨z,hz',hn⟩ := (h.bound.mono hy).exists_third hc ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz'
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    have h₃ : len B*i ≠ j := ne_of_apply_ne f (ne₁₃_of_not_collinear hn)
    have h₄ : len B*i+1 ≠ j := ne_of_apply_ne f (ne₂₃_of_not_collinear hn)
    exact ⟨j,by omega,h₂,fun ht => hn ((collinear_iff_turn ha (ne₁₃_of_not_collinear hn)).mpr ht)⟩
  choose! k hl hu ht using he
  exact ⟨k,hl,hu,ht⟩

theorem Blocks.live (g : Blocks B r f k) (hi : i < count B r) : k i < r :=
  (g.upper _ hi).trans_le (room hi)

def triangle (B : ℕ) (f : ℕ → ℂ) (k : ℕ → ℕ) (i : ℕ) : Tri :=
  ⟨f (len B*i),f (len B*i+1),f (k i)⟩

def span (B : ℕ) (t : ℂ → ℂ → ℕ) (f : ℕ → ℂ) (k : ℕ → ℕ) (x : ℂ) (i : ℕ) : ℕ :=
  t x (f (k i)) - t x (f (len B*i))

def watch (A : Finset ℂ) (B D : ℕ) (t : ℂ → ℂ → ℕ) (f : ℕ → ℂ)
    (k : ℕ → ℕ) (i : ℕ) : Finset ℂ :=
  A.filter fun x => span B t f k x i < width B D

theorem span_sum (h : OrderedCross A Y B D r t f) (g : Blocks B r f k) (hx : x ∈ A) :
    ∑ i ∈ range (count B r), span B t f k x i ≤ D*r := by
  have hs (n : ℕ) (hn : n < count B r) :
      ∑ i ∈ range (n+1), span B t f k x i ≤ t x (f (k n)) := by
    induction n with
    | zero => simp [span]
    | succ n ih =>
      have hi := ih (by omega)
      have hl := g.lower _ hn
      have he := h.increasing _ hx _ _ (g.upper n (by omega))
        (show len B*(n+1) < r by have := g.live hn;omega)
      have hu := h.increasing _ hx (len B*(n+1)) (k (n+1)) (by omega) (g.live hn)
      rw [sum_range_succ]
      unfold span at *
      omega
  generalize he : count B r = n
  cases n with
  | zero => simp
  | succ n =>
    have hn : n < count B r := by omega
    exact (hs n hn).trans (h.small _ hx _ (h.mem _ (g.live hn))).le

theorem watch_many (h : OrderedCross A Y B D r t f) (g : Blocks B r f k)
    (hr : len B ≤ r) (hx : x ∈ A) :
    r ≤ budget B D * ((range (count B r)).filter fun i => x ∈ watch A B D t f k i).card := by
  let q := fun i => x ∈ watch A B D t f k i
  let N := count B r
  let G := (range N).filter q
  let H := (range N).filter (fun i => ¬q i)
  have he : G.card + H.card = N := (card_filter_add_card_filter_not ..).trans (card_range _)
  have hb : H.card*width B D ≤ D*r := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset (filter_subset _ _)).trans
      (h.span_sum g hx))
    exact fun i hi => le_of_not_gt fun ht => (mem_filter.mp hi).2 (mem_filter.mpr ⟨hx,ht⟩)
  have hu : r ≤ 2*len B*N := recover hr
  have hh : 2*H.card ≤ N := by
    have hd : 0 < D := Nat.pos_of_mul_pos_right
      ((Nat.zero_le _).trans_lt (h.small _ hx _ (h.mem 0 ((len_pos _).trans_le hr))))
    apply Nat.le_of_mul_le_mul_left _ (mul_pos (mul_pos (show 0 < 2 by decide) hd) (len_pos B))
    unfold width at hb
    linarith only [hb,Nat.mul_le_mul_left D hu,Nat.zero_le H.card]
  change r ≤ budget B D * G.card
  have h₁ : N ≤ 2*G.card := by omega
  exact hu.trans ((Nat.mul_le_mul_left _ h₁).trans (by
    rw [show 2*len B*(2*G.card)=4*len B*G.card by ring]
    exact Nat.mul_le_mul_right _ (by unfold budget;omega)))

end OrderedCross

end Directions.BandGap.Lift

