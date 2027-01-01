/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferPatch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Consecutive disjoint blocks and their total discarded mass
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ} {L : ℕ} {R : ℝ} {c : ℕ → ℝ}


def beginAt (m j : ℕ) := j*(m+1)
def endAt (m j : ℕ) := beginAt m j+m
def stride (b m j : ℕ) := 2^(beginAt m j)*b
def blockCost (c : ℕ → ℝ) (m j : ℕ) := ∑ r ∈ Icc (beginAt m j) (endAt m j), c r

theorem end_valid (m : ℕ) (hj : j < L) : endAt m j < beginAt m L := by
  have h := Nat.mul_le_mul_right (m+1) hj
  rw [Nat.succ_mul] at h
  unfold endAt beginAt
  omega

theorem stride_le (b m : ℕ) (hj : j ≤ L) : stride b m j ≤ stride b m L :=
  Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj))

theorem stride_ge (b m j : ℕ) : b ≤ stride b m j :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem block_total (c : ℕ → ℝ) (m L : ℕ) :
    (∑ j ∈ range L, blockCost c m j) = ∑ t ∈ range (beginAt m L), c t := by
  induction L with
  | zero => simp [beginAt]
  | succ L ih =>
    have hb : beginAt m (L+1) = beginAt m L + (m+1) := by
      simp [beginAt,add_mul]
    have hi : Icc (beginAt m L) (endAt m L) = Ico (beginAt m L) (beginAt m (L+1)) := by
      ext t
      simp only [mem_Icc,mem_Ico,hb,endAt]
      omega
    rw [sum_range_succ,ih,blockCost,hi,sum_Ico_eq_sum_range,hb,sum_range_add,
      Nat.add_sub_cancel_left]

theorem table_block (hz : Z.On P C) (hc : Ledger Z.M (b*Z.N) (beginAt m L) G Z.f c)
    (hr : ∀ x ∈ G, Comparable Z.M Z.N A (Z.label P) x)
    (hg : q*(range Z.M \ G).card ≤ Z.M)
    (hb : 0 < b) (hframe : frame A a H k ≤ 2^m)
    (hfit : A*(H*stride b m L) ≤ Z.small) (hedge : q*(12*stride b m L) ≤ Z.small)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k) (hj : j < L) :
    ∃ V : Finset (ℂ × ℂ),
      Approved P Z.X Z.Y V H (stride b m j) (factor A a*k*stride b m j) k F ∧
      q*(V.card:ℝ) ≤ 2*(Z.M:ℝ) + q*blockCost c m j := by
  let r := beginAt m j
  let s := endAt m j
  let T := stride b m j
  have ht : 0 < T := hb.trans_le (stride_ge ..)
  have hs : r ≤ s := Nat.le_add_right _ _
  have hs' := end_valid m hj
  obtain ⟨E,hE,hd,hpass⟩ := hc.good r s hs hs'
  have hv : 2^r*(b*Z.N) = Z.N*T := by unfold T stride r;ring
  have htop : frame A a H k*(Z.N*T) ≤ 2^s*(b*Z.N) := by
    rw [←hv,show s = r+m from rfl,pow_add,mul_comm ((2:ℕ)^r) (2^m),mul_assoc (2^m)]
    exact Nat.mul_le_mul_right _ hframe
  have hfit' := (Nat.mul_le_mul_left A (Nat.mul_le_mul_left H
    (stride_le b m hj.le))).trans hfit
  have hbn := Nat.mul_pos hb Z.N_pos
  refine ⟨_,hz.approve (fun x hx => hr x (hE hx)) hpass hbn hs ht hv htop hfit' hF ha hA hk,?_⟩
  have h₁ : 2^s*(b*Z.N) ≤ stride b m L*Z.N := by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs'.le))
  have h₂ : q*(12*(2^s*(b*Z.N))) ≤ Z.M := by
    calc
      _ ≤ q*(12*(stride b m L*Z.N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
      _ = Z.N*(q*(12*stride b m L)) := by ring
      _ ≤ _ := by rw [Z.card_M];exact Nat.mul_le_mul_left _ hedge
  have h₃ := discard_price hg hd h₂
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (Nat.cast_nonneg q)).trans h₃

def Run (P X Y : Finset ℂ) (H b m L k A a q : ℕ) (F : ℝ)
    (V : ℕ → Finset (ℂ × ℂ)) :=
  (∀ j ∈ range L, Approved P X Y (V j) H (stride b m j)
    (factor A a*k*stride b m j) k F) ∧
  q*(∑ j ∈ range L, (V j).card) ≤ 3*L*(X.card*Y.card)

theorem table_run (hz : Z.On P C) (hc : Ledger Z.M (b*Z.N) (beginAt m L) G Z.f c)
    (hr : ∀ x ∈ G, Comparable Z.M Z.N A (Z.label P) x)
    (hg : q*(range Z.M \ G).card ≤ Z.M)
    (hb : 0 < b) (hframe : frame A a H k ≤ 2^m)
    (hfit : A*(H*stride b m L) ≤ Z.small) (hedge : q*(12*stride b m L) ≤ Z.small)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k)
    (hcost : (∑ r ∈ range (beginAt m L), c r) ≤ R*Z.M) (hL : q*R ≤ L) :
    ∃ V, Run P Z.X Z.Y H b m L k A a q F V := by
  have h (j : ℕ) (hj : j ∈ range L) :=
    table_block hz hc hr hg hb hframe hfit hedge hF ha hA hk (mem_range.mp hj)
  choose! V hV hprice using h
  refine ⟨V,hV,?_⟩
  have h₁ := sum_le_sum (s:=range L) hprice
  rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,
    block_total] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg q)
  have h₃ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg Z.M)
  have h₄ : q*(∑ j ∈ range L, ((V j).card:ℝ)) ≤ 3*(L:ℝ)*Z.M := by
    linarith only [h₁,h₂,h₃]
  change q*(∑ j ∈ range L, (V j).card) ≤ 3*L*Z.M
  exact_mod_cast h₄

def Allocation (C q A : ℕ) (R : ℝ) :=
  ∀ {P : Finset ℂ} {T : Table} {B b d : ℕ},
    T.On P C → LineBound P B → B^2 ≤ T.small → A*(B+1)*T.N ≤ b →
    ∃ (G : Finset ℕ) (c : ℕ → ℝ),
      G ⊆ range T.M ∧ q*(range T.M \ G).card ≤ T.M ∧
      (∀ i ∈ G, Comparable T.M T.N A (T.label P) i) ∧
      Ledger T.M b d G T.f c ∧
      (∑ r ∈ range d, c r) ≤ R*T.M

theorem patch_run (hall : Allocation C q A R)
    (hp : Patch P X Y C) (hc : Rank.Projection.Clean P) (hl : LineBound P B)
    (hB : B^2 ≤ min X.card Y.card) (hb : 0 < b) (hsize : A*(B+1) ≤ b)
    (hframe : frame A a H k ≤ 2^m)
    (hfit : A*(H*stride b m L) ≤ min X.card Y.card)
    (hedge : q*(12*stride b m L) ≤ min X.card Y.card)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k) (hL : q*R ≤ L) :
    ∃ V, Run P X Y H b m L k A a q F V := by
  obtain ⟨Z,hz⟩ := patch_table hp
  have he : Z.small = min X.card Y.card := by rw [Table.small,hz.rows,hz.cols]
  have h := hz.on hp hc
  rw [←he] at hB hfit hedge
  obtain ⟨G,c,_,hg,hr,hc',hcost⟩ := hall (b:=b*Z.N) (d:=beginAt m L) h hl hB
    (Nat.mul_le_mul_right _ hsize)
  rw [←hz.rows,←hz.cols]
  exact table_run h hc' hr hg hb hframe hfit hedge hF ha hA hk hcost hL

end Directions.BandGap.Lift.Polar
