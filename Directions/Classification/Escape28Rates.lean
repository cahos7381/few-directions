module

public import Directions.Classification.Escape28One
public import Directions.Classification.Escape28Small

/-!
# Matching the angular aperture to a sequence of spatial radii

At level j the occupancy divisor is 2^min(2^j, floor(log₂ n / 6)).
This choice interpolates between a fixed power bound and the fine scale cutoff.
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28

variable {n a p j C : ℕ} {ρ B q : ℝ} {P : Finset ℂ} {x y : ℂ}

def rate (n j : ℕ) := min (2^j) (Nat.log 2 n / 6)

def mesh (ρ : ℝ) (j : ℕ) := ρ^(2^j)

def pile (P : Finset ℂ) (ρ : ℝ) (j : ℕ) :=
  loaded P (mesh ρ j) (2^rate P.card j)

def toll (a : ℕ) := 384*a^2+7

structure Base (B q : ℝ) (a : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ q
  unit : ρ ≤ 1/4
  low : ρ ≤ q^(2*toll a)
  pay : 32*B^3*ρ ≤ q^(2*toll a)

theorem pick_base (hq : 0 < q) (B : ℝ) (a : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ Base B q a (Real.exp (-(C:ℝ))) := by
  have ht : Tendsto (fun C : ℕ => Real.exp (-(C:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh := ht.eventually_lt_const hq
  have hl := ht.eventually_lt_const (by positivity : 0 < q^(2*toll a))
  have hu := ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)
  have hp := (ht.const_mul (32*B^3)).eventually_lt_const
    (show 32*B^3*0 < q^(2*toll a) by rw [mul_zero]; positivity)
  obtain ⟨C,hC,h₁,h₂,h₃,h₄⟩ :=
    ((eventually_ge_atTop 1).and (hh.and (hu.and (hl.and hp)))).exists
  exact ⟨C,hC,Real.exp_pos _,h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem mesh_exp (C j : ℕ) :
    mesh (Real.exp (-(C:ℝ))) j = Real.exp (-((C:ℝ)*2^j)) := by
  rw [mesh,← Real.exp_natCast_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  ring

theorem mesh_next (ρ : ℝ) (j : ℕ) : mesh ρ (j+1) = (mesh ρ j)^2 := by
  rw [mesh,mesh,pow_succ 2 j,pow_mul]

theorem Base.anti (h : Base B q a ρ) : Antitone (mesh ρ) :=
  fun _ _ hh => pow_le_pow_of_le_one h.pos.le (by linarith [h.unit])
    (Nat.pow_le_pow_right (by decide) hh)

theorem Base.radius (h : Base B q a ρ) (j : ℕ) : 0 < mesh ρ j ∧ mesh ρ j ≤ q := by
  refine ⟨pow_pos h.pos _,?_⟩
  have hh := h.anti (Nat.zero_le j)
  simp only [mesh,pow_zero,pow_one] at hh
  exact hh.trans h.small

theorem Base.advance (h : Base B q a ρ) (hq : 0 < q) (hu : q ≤ 1)
    (n j : ℕ) :
    32*mesh ρ (j+1)*B^3 ≤ aperture q a (rate n (j+1)) * mesh ρ j * q^3 := by
  have hh (m : ℕ) (hm : 1 ≤ m) : 32*B^3*ρ^m ≤ (q^(2*toll a))^m := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [hk,pow_succ' ρ k,pow_succ' (q^(2*toll a)) k,← mul_assoc]
    exact mul_le_mul h.pay (pow_le_pow_left₀ h.pos.le h.low _) (pow_nonneg h.pos.le _)
      (by positivity)
  have hm := hh (2^j) (Nat.one_le_pow _ _ (by decide))
  rw [← pow_mul] at hm
  have h₁ : 4*(depth a (rate n (j+1))+1)+3 ≤ 2*toll a*2^j := by
    have hi : rate n (j+1) ≤ 2*2^j := by rw [mul_comm,← pow_succ]; exact min_le_left _ _
    unfold depth toll
    linarith only [Nat.mul_le_mul_left (a^2) hi,show 1 ≤ 2^j from Nat.one_le_pow _ _ (by decide)]
  have h₂ := hm.trans (pow_le_pow_of_le_one hq.le hu h₁)
  rw [pow_add] at h₂
  rw [mesh_next,aperture,tooth,mesh]
  linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg h.pos.le (2^j))]

theorem rate_six (hn : 0 < n) (j : ℕ) : (2^rate n j)^6 ≤ n := by
  have h : rate n j*6 ≤ Nat.log 2 n :=
    (Nat.mul_le_mul_right 6 (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 hn.ne')

theorem rate_lower (h₁ : p*j ≤ 2^j) (h₂ : 2^(6*p*j) ≤ n) : p*j ≤ rate n j := by
  apply le_min h₁
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) h₂
  rw [Nat.le_div_iff_mul_le (by decide)]
  linarith

theorem pile_inside (hs : Slack P B a q) (hB : 0 < B)
    (hu : Sparse P q (P.card/a)) (hq : 0 < q) (hsmall : 16*q ≤ 1)
    (hb : Base B q a ρ) (hi : 0 < rate P.card (j+1))
    (hlarge : 16*a ≤ 2^rate P.card (j+1)) (hx : x ∈ pile P ρ (j+1)) :
    pile P ρ (j+1) ⊆ node P (mesh ρ j) x := by
  intro y hy
  obtain ⟨hr,hrq⟩ := hb.radius (j+1)
  have hh := one_cluster hs hB hu hq hsmall hr hrq hi rfl hlarge (rate_six hs.size _) hx hy
  refine mem_node.mpr ⟨(mem_filter.mp hy).1,?_⟩
  rw [dist_comm,dist_eq_norm]
  have hδ : 0 < aperture q a (rate P.card (j+1)) := pow_pos hq _
  have hh' := hh.trans_le (hb.advance hq (by linarith) P.card j)
  exact (lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hh' (by positivity)) hδ.le).le

end Directions.BandGap.Escape28
