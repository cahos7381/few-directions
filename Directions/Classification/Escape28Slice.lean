module

public import Directions.Classification.Escape28Entropy

/-!
# A two-level ladder for directions and points

The upper ratio is fixed within each block, with many angular windows.
The next block starts below the squares of all the preceding radii.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P D : Finset ℂ} {L M H R a b : ℕ} {s q t r : ℝ}

def bad (D : Finset ℂ) (a : ℕ) (q t : ℝ) :=
  D.filter fun x => (1 + (a:ℝ)⁻¹) * (node D t x).card < ((node D (t/q^4) x).card:ℝ)

def unstable (P : Finset ℂ) (L : ℕ) (q t : ℝ) :=
  P.filter fun x => (node P (t^2) x).card ≤ L ∧ node P (t^2) x ≠ node P q x

structure Slice (P D : Finset ℂ) (a L : ℕ) (s r q t : ℝ) : Prop where
  small : q ≤ s
  pos : 0 < q
  start : 0 < t
  thin : t ≤ q^8
  lower : r ≤ t^2
  cost : a*((bad D a q t).card + (unstable P L q t).card) ≤ P.card

def level (s : ℝ) (b : ℕ) (j : ℕ) := s^(b^j)

def windows (s : ℝ) (b j k : ℕ) := level s b j ^ (4*(k+1))

theorem level_anti (hs : 0 < s) (hu : s ≤ 1) (hb : 1 ≤ b) : Antitone (level s b) :=
  fun _ _ h => pow_le_pow_of_le_one hs.le hu (Nat.pow_le_pow_right hb h)

theorem level_small (hs : 0 < s) (hu : s ≤ 1) (hb : 1 ≤ b) (j : ℕ) :
    level s b j ≤ s := by
  simpa only [level,pow_zero,pow_one] using level_anti hs hu hb (Nat.zero_le j)

theorem level_pos (hs : 0 < s) (b j : ℕ) : 0 < level s b j := pow_pos hs _

theorem next_level (s : ℝ) (b j : ℕ) :
    level s b (j+1) = (level s b j)^b := by simp only [level,pow_succ b j,pow_mul]

theorem window_ratio (hs : 0 < s) (b j k : ℕ) :
    windows s b j (k+1) / (level s b j)^4 = windows s b j k := by
  unfold windows
  rw [show 4*(k+1+1) = 4*(k+1)+4 by omega,pow_add]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (level_pos hs b j).ne')

theorem slice (P D : Finset ℂ) (hs : 0 < s) (hu : s ≤ 1)
    (hb : 8*(M+1) ≤ b) (ha : 0 < a)
    (hd : (D.card : ℝ) ≤ (1+(a:ℝ)⁻¹)^R)
    (hh : 0 < H) (hm : 0 < M)
    (hcost : a*(D.card*R + M*(P.card*(L+1))) ≤ H*M*P.card)
    (hr : r ≤ level s b H) :
    ∃ q t, Slice P D a L s r q t := by
  have hb' : 1 ≤ b := by omega
  have hq := level_anti hs hu hb'
  have hp := level_pos hs b
  have hq' (j) : level s b j ≤ 1 := (level_small hs hu hb' j).trans hu
  have ht (j k) : 0 < windows s b j k := pow_pos (hp j) _
  have hw (j) : Antitone (windows s b j) := fun _ _ h =>
    pow_le_pow_of_le_one (hp j).le (hq' j) (by omega)
  have hn (j) : windows s b (j+1) 0 ≤ windows s b j M := by
    refine (pow_le_of_le_one (hp (j+1)).le (hq' (j+1)) (by omega : 4*(0+1) ≠ 0)).trans ?_
    rw [next_level]
    exact pow_le_pow_of_le_one (hp j).le (hq' j) (by omega)
  have hρ : 1 < 1+(a:ℝ)⁻¹ := lt_add_of_pos_right _ (by positivity)
  obtain ⟨j,hj,k,hk,h⟩ := simultaneous P D hq (fun j k => (ht j k).le) hw hn hρ hd hh hm hcost
  let q := level s b j
  let t := windows s b j (k+1)
  have h₁ : level s b (j+1) ≤ t^2 := by
    rw [next_level]
    unfold t windows
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (hp j).le (hq' j) (by omega)
  have h₂ : t^2 ≤ q := by
    unfold t windows
    rw [← pow_mul]
    exact pow_le_of_le_one (hp j).le (hq' j) (by omega : 4*(k+1+1)*2 ≠ 0)
  have hep : bad D a q t = poor D (sizeAt D (windows s b j)) (1+(a:ℝ)⁻¹) k := by
    unfold bad poor sizeAt t q
    rw [window_ratio hs]
  have heu : unstable P L q t ⊆ changes P L (level s b) j := by
    intro x hx
    obtain ⟨hx,hl,hne⟩ := mem_filter.mp hx
    exact of_not_not (fun hh => hne (stable_load hx hh h₁ h₂ hl))
  refine ⟨q,t,level_small hs hu hb' j,hp j,ht _ _,?_,(hr.trans (hq hj)).trans h₁,?_⟩
  · exact pow_le_pow_of_le_one (hp j).le (hq' j) (by omega)
  · rw [hep]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_le_card heu) _)).trans h

end Directions.BandGap.Escape28
