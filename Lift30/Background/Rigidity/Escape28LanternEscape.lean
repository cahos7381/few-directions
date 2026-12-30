module

public import Lift30.Background.Rigidity.Escape28LanternSeparated

/-!
# The deterministic row criterion

A positive-density row with few equal or close velocities and tight
tails of the original local clock counts has subcubic additive energy.
No rate of convergence and no uniform bound on clock multiplicities
are assumed.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

variable {P : Finset ℂ} {R T B A H : ℕ} {F : ℕ → Finset ℂ} {m : ℤ → ℕ}

def times (R T : ℕ) : Finset ℤ :=
  Icc (-(2*(R:ℤ)*T)) (2*(R:ℤ)*T)

def clear (R : ℕ) (x y : ℂ) := 1 ≤ (R:ℝ)*|x.re-y.re|

theorem clear_interior {x y : ℂ} (hx : |x.im| ≤ T) (hy : |y.im| ≤ T)
    (h : clear R x y) : interior (times R T) x y := by
  unfold clear at h
  have he : x.re ≠ y.re := by
    intro he
    norm_num [he] at h
  have hg : |(y.im-x.im)/(y.re-x.re)| ≤ 2*(R:ℝ)*T := by
    rw [abs_div,abs_sub_comm y.re]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mpr
    apply ((abs_sub ..).trans (add_le_add hy hx)).trans
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) T)]
  unfold interior band times
  rw [Complex.sub_im,Complex.sub_re]
  refine ⟨he,mem_Icc.mpr ⟨Int.le_floor.mpr ?_,Int.floor_le_iff.mpr ?_⟩⟩
  · push_cast
    exact (abs_le.mp hg).1
  push_cast
  exact (abs_le.mp hg).2.trans_lt (lt_add_one _)

theorem waste_clear (h : ∀ x ∈ P, |x.im| ≤ T) (R : ℕ) :
    waste P (interior (times R T)) ≤ waste P (clear R) := by
  apply sum_le_sum
  intro x hx
  apply card_le_card
  intro y hy
  obtain ⟨hy,hh⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,fun he => hh (clear_interior (h x hx) (h y hy) he)⟩

structure Samples (F : ℕ → Finset ℂ) (m : ℤ → ℕ) (B A : ℕ) : Prop where
  pos : 0 < A
  density : ∀ᶠ T in atTop, T ≤ A*(F T).card
  box : ∀ᶠ T in atTop, ∀ p ∈ F T, |p.re| ≤ B ∧ |p.im| ≤ T
  speed : ∀ q : ℕ, ∃ R : ℕ, ∀ᶠ T in atTop, q*waste (F T) (clear R) ≤ (F T).card^2
  counts : ∀ R q : ℕ, ∃ K : ℕ, ∀ᶠ T in atTop, q*tail (times R T) m K ≤ (F T).card
  read : ∀ R : ℕ, ∀ᶠ T in atTop, Reads (F T) m (times R T)

theorem Samples.energy (h : Samples F m B A) (C : ℕ) :
    ∀ᶠ T in atTop, C*Dilations.additive (F T) < (F T).card^3 := by
  obtain ⟨R,hR⟩ := h.speed (2*toll C)
  obtain ⟨K,hK⟩ := h.counts R (2*toll C)
  filter_upwards [h.density,h.box,hR,hK,h.read R,eventually_ge_atTop (A*energyThreshold C K)]
    with T hn hb hv hw hr ht
  apply hr.sparse (K:=K) (Nat.le_of_mul_le_mul_left (ht.trans hn) h.pos)
  have hh := waste_clear (P:=F T) (T:=T) (fun x hx => (hb x hx).2) R
  linarith only [hv,Nat.mul_le_mul_left (2*toll C) hh,Nat.mul_le_mul_left (F T).card hw]

theorem Samples.distinct_vectors (h : Samples F m B A) (q D : ℕ) :
    ∀ᶠ T in atTop, ∀ E ⊆ (F T) ×ˢ (F T), (F T).card^2 ≤ q*E.card →
      D*(F T).card < (E.image delta).card := by
  filter_upwards [h.energy (q^2*D)] with T he E hs hd
  exact distinct hs hd he

theorem Samples.no_discrete (h : Samples F m B A) (q H : ℕ) :
    ∀ᶠ T in atTop, ∀ E ⊆ (F T) ×ˢ (F T), (F T).card^2 ≤ q*E.card →
      ¬ apart (E.image delta) H := by
  let D := (4*B*H+1)*(4*H+1)*A
  filter_upwards [h.energy (q^2*D),h.density,h.box,eventually_ge_atTop 1]
    with T hv hn hb ht E he hg
  apply not_apart he hg hv hb
  have hi : 4*T*H+1 ≤ (4*H+1)*T := by linarith only [ht]
  unfold D
  apply (Nat.mul_le_mul_left (4*B*H+1) hi).trans
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)).trans_eq (by ring)

end Directions.BandGap.Escape28.Shift
