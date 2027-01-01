/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferChoice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Selecting all block scales under subpower hypotheses
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ} {L : ℕ}


namespace Growth

variable {n e g : ℕ → ℕ}

theorem fixed (hn : Tendsto n atTop atTop) (C : ℕ) : Subpower (fun _ => C) n :=
  fun k => hn.eventually (eventually_gt_atTop (C^k))

theorem mono (hg : Subpower g n) (hle : ∀ i, e i ≤ g i) : Subpower e n := by
  intro k
  filter_upwards [hg k] with i hi using (Nat.pow_le_pow_left (hle i) k).trans_lt hi

theorem power (hg : Subpower g n) (m : ℕ) : Subpower (fun i => g i ^ m) n := by
  intro k
  filter_upwards [hg (m*k)] with i hi
  rwa [pow_mul] at hi

theorem larger (hg : Subpower g n) (he : Subpower e n) :
    Subpower (fun i => max (g i) (e i)) n := by
  intro k
  filter_upwards [hg k,he k] with i hi hj
  rcases le_total (g i) (e i) with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

theorem product (hg : Subpower g n) (he : Subpower e n) :
    Subpower (fun i => g i*e i) n := by
  refine mono (power (larger hg he) 2) ?_
  intro i
  rw [pow_two]
  exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)

theorem small (hg : Subpower g n) : ∀ᶠ i in atTop, g i < n i := by
  simpa only [pow_one] using hg 1

end Growth

theorem possible (m : ℕ) : ∃ j : ℕ, m ≤ 2^j := ⟨m,Nat.lt_two_pow_self.le⟩

def depth (m : ℕ) := Nat.find (possible m)

theorem depth_ge (m : ℕ) : m ≤ 2^depth m := Nat.find_spec (possible m)

theorem depth_le (hm : 0 < m) : 2^depth m ≤ 2*m := by
  cases he : depth m with
  | zero => simp;omega
  | succ j =>
    have hh : 2^j < m := lt_of_not_ge (Nat.find_min (possible m)
      (show j < depth m by omega))
    rw [pow_succ']
    omega

def bottom (A B M : ℕ) := (A+1)*(B+1)^(M+1)

theorem bottom_target (hA : 0 < A) (B M : ℕ) : (B+1)^M < bottom A B M := by
  have hb : 0 < B+1 := by omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_right hb (Nat.le_succ M))
  exact lt_mul_of_one_lt_left (by positivity) (by omega : 1 < A+1)

theorem bottom_lower (A B M : ℕ) : A*(B+1) ≤ bottom A B M :=
  Nat.mul_le_mul (Nat.le_succ _) (Nat.le_self_pow (by omega) _)

theorem stride_upper (b m L : ℕ) (hm : 0 < m) :
    stride b (depth m) L ≤ (4*m)^L*b := by
  unfold stride beginAt
  rw [Nat.mul_comm L,pow_mul,pow_succ']
  exact Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by have := depth_le hm;omega) _)

theorem adequate_eventually {n H B : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hB : Subpower (fun i => B i+1) n) (hH : Subpower H n)
    (hA : 0 < A) (ha : 0 < a) (hk : 0 < k) (C L M : ℕ) :
    ∀ᶠ i in atTop, ∃ b m, Adequate (n i) C A a (B i) (H i) k M b m L := by
  let b := fun i => bottom A (B i) M
  let v := fun i => frame A a (H i) k
  let t := fun i => stride (b i) (depth (v i)) L
  have c := Growth.fixed hn
  have h₁ : Subpower b n := Growth.product (c (A+1)) (Growth.power hB (M+1))
  have h₂ : Subpower v n :=
    Growth.larger (Growth.product (c (3*A)) hH) (c (1000000*A*a*k))
  have h₃ : Subpower t n :=
    Growth.mono (Growth.product (Growth.power (Growth.product (c 4) h₂) L) h₁)
      (fun i => stride_upper _ _ _ (frame_pos ha hA hk _))
  have h₄ := Growth.product (c (factor A a*k)) h₃
  have h₅ := Growth.product hH h₃
  have h₆ : Subpower B n := Growth.mono hB fun i => Nat.le_succ _
  have h₇ : Subpower (fun i => cut C A (B i) (H i) (t i)) n :=
    Growth.larger (Growth.power h₆ 2)
      (Growth.larger (Growth.product (c A) h₅)
        (Growth.product (c (precision C)) (Growth.product (c 12) h₃)))
  have h₈ := Growth.product (c C) (Growth.power h₇ 2)
  filter_upwards [Growth.small h₄,Growth.small (Growth.power h₅ 4),Growth.small h₈]
    with i htop hcover hspare
  exact ⟨b i,depth (v i),bottom_target hA _ _,bottom_lower _ _ _,depth_ge _,htop.le,
    hcover.le,hspare⟩

theorem AngularBudget.choice {P : ℕ → Finset ℂ} {B : ℕ → ℕ}
    (h : AngularBudget) (hc : ∀ n, Rank.Projection.Clean (P n))
    (hb : ∀ n, LineBound (P n) (B n))
    (hsmall : Subpower (fun n => B n+1) (fun n => (P n).card))
    (hN : Tendsto (fun n => (P n).card) atTop atTop)
    (hl : Localization P) : ScaleChoice P B := by
  intro F hF q H hH
  obtain ⟨C,hC⟩ := hl q
  obtain ⟨A,R,hA,hR,hall⟩ := h C (precision C)
  obtain ⟨a,ha⟩ := exists_nat_gt F
  obtain ⟨L,hL⟩ := exists_nat_gt ((precision C:ℝ)*R)
  have ha' : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith)
  have hL' : 0 < L := by
    exact_mod_cast (show (0:ℝ) < L from (by positivity : (0:ℝ) ≤ precision C*R).trans_lt hL)
  refine ⟨2*(C+1),factor A a,?_⟩
  intro k hk M
  filter_upwards [hC,adequate_eventually hN hsmall hH hA ha' hk C L M] with n hlocal hn
  obtain ⟨b,m,hgood⟩ := hn
  exact hgood.choice hall (hc n) (hb n) hlocal hF ha.le hA hk hL' hL.le

end Directions.BandGap.Lift.Polar
