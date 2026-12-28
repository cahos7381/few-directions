module

public import Directions.Occupancy.Basic

/-!
# Discrete variation and disjoint intervals of ranks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

def gap (i j : ℕ) := i-j + (j-i)

theorem gap_comm (i j : ℕ) : gap i j = gap j i := by unfold gap;omega

theorem gap_refl (i : ℕ) : gap i i = 0 := by unfold gap;omega

theorem gap_triangle (i j t : ℕ) : gap i t ≤ gap i j + gap j t := by unfold gap;omega

theorem gap_mul (n i j : ℕ) : gap (n*i) (n*j) = n*gap i j := by
  simp only [gap,mul_add,Nat.mul_sub]

theorem gap_sum (E : Finset α) (f g : α → ℕ) :
    gap (∑ e ∈ E, f e) (∑ e ∈ E, g e) ≤ ∑ e ∈ E, gap (f e) (g e) := by
  induction E using Finset.induction_on with
  | empty => simp [gap]
  | @insert e E h ih =>
    simp only [sum_insert h]
    unfold gap at *
    omega

def travel (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, gap (f i) (f (i+1))

theorem travel_mono (f : ℕ → ℕ) : Monotone (travel f) := by
  exact monotone_nat_of_le_succ fun i => by rw [travel,travel,sum_range_succ];omega

theorem travel_bound (f : ℕ → ℕ) (h : i ≤ j) :
    travel f i + gap (f i) (f j) ≤ travel f j := by
  induction j, h using Nat.le_induction with
  | base => rw [gap_refl,add_zero]
  | succ j _ ih =>
    have := gap_triangle (f i) (f j) (f (j+1))
    rw [show travel f (j+1) = travel f j + gap (f j) (f (j+1)) from sum_range_succ ..]
    omega

theorem travel_sum (E : Finset α) (f : α → ℕ → ℕ) (n : ℕ) :
    travel (fun i => ∑ e ∈ E, f e i) n ≤ ∑ e ∈ E, travel (f e) n := by
  unfold travel
  rw [sum_comm (s := E)]
  exact sum_le_sum fun _ _ => gap_sum .. 

def clip (k b x : ℕ) := min k (x-b*k)

theorem clip_mono (k b : ℕ) : Monotone (clip k b) := by
  intro i j h
  unfold clip
  omega

theorem clips (k m i : ℕ) : (∑ b ∈ range m, clip k b i) = min (m*k) i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,clip,add_mul,one_mul]
    omega

theorem clips_gap (k m i j : ℕ) :
    (∑ b ∈ range m, gap (clip k b i) (clip k b j)) ≤ gap i j := by
  suffices h : ∀ i j, i ≤ j →
      (∑ b ∈ range m, gap (clip k b i) (clip k b j)) ≤ gap i j by
    rcases le_total i j with hij|hij
    · exact h _ _ hij
    simpa only [gap_comm] using h _ _ hij
  intro x y h
  have hh : (∑ b ∈ range m, gap (clip k b x) (clip k b y)) +
      (∑ b ∈ range m, clip k b x) = ∑ b ∈ range m, clip k b y := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun b _ => by have := clip_mono k b h; unfold gap;omega
  rw [clips,clips] at hh
  unfold gap at hh ⊢
  omega

def miss (k b x y : ℕ) := k - clip k b (x+k) + clip k (b+2) y

theorem miss_gaps (k m i j t u : ℕ) :
    (∑ b ∈ range m, gap (miss k b i t) (miss k b j u)) ≤ gap i j + gap t u := by
  have hs := clips_gap k (m+2) t u
  rw [add_comm m 2,sum_range_add] at hs
  have ht := clips_gap k m (i+k) (j+k)
  apply le_trans (b := (∑ b ∈ range m, gap (clip k b (i+k)) (clip k b (j+k))) +
    (∑ b ∈ range m, gap (clip k (2+b) t) (clip k (2+b) u)))
  · rw [←sum_add_distrib]
    apply sum_le_sum
    intro b _
    rw [add_comm 2 b]
    unfold miss gap
    omega
  rw [show gap (i+k) (j+k) = gap i j by unfold gap;omega] at ht
  exact Nat.add_le_add ht ((Nat.le_add_left ..).trans hs)


theorem miss_zero (hx : b*k ≤ i) (hy : j ≤ (b+2)*k) : miss k b i j = 0 := by
  unfold miss clip
  omega

theorem near (h : miss k b i j < k) : b*k ≤ i+k ∧ j ≤ b*k+3*k := by
  unfold miss clip at h
  rw [add_mul] at h
  omega

theorem motion_sum (k m n : ℕ) (x y : ℕ → ℕ) :
    (∑ b ∈ range m, travel (fun t => miss k b (x t) (y t)) n) ≤ travel x n + travel y n := by
  unfold travel
  rw [sum_comm,←sum_add_distrib]
  exact sum_le_sum fun t _ => miss_gaps ..

end Sweep

end Directions
