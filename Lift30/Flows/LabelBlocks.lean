/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LabelSparse

/-!
# Three linearly large blocks of separated heavy labels
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
    {u τ : ℤ → ℝ} {S : Scene R w u τ J} {t a b : ℤ} {k m : ℕ} {ρ : ℝ}

def NearbyClock (τ : ℤ → ℝ) (m : ℕ) :=
  ∀ a ∈ Tail.axis (m/2), ∀ t ∈ interval a (m/8), |τ t - (a:ℝ)| ≤ 5/32*m

theorem nearby_clock (ht : Row.Trend τ 1) : ∀ᶠ m in atTop, NearbyClock τ m := by
  filter_upwards [ht.uniform tendsto_id 1 (show (0:ℝ) < 1/32 by norm_num)]
    with m hm a ha t he
  have h : t ∈ Row.axis (1*id m) := by
    simp only [interval,Tail.axis,Row.axis,id_eq,mem_Icc] at he ha ⊢
    omega
  have hh := hm t h
  rw [mul_one,id_eq] at hh
  have h₁ : (8:ℝ)*|(t:ℝ)-a| ≤ m := by
    exact_mod_cast (show 8*|t-a| ≤ (m:ℤ) by
      simp only [interval,mem_Icc] at he;rcases abs_choice (t-a) with h₀|h₀ <;> omega)
  linarith only [hh,h₁,abs_sub_le (τ t) (t:ℝ) a]

theorem NearbyClock.bound (h : NearbyClock τ m) (ha : a ∈ Tail.axis (m/2))
    (he : t ∈ interval a (m/8)) : |τ t| ≤ m := by
  have h₁ : (2:ℝ)*|(a:ℝ)| ≤ m := by
    exact_mod_cast (show 2*|a| ≤ (m:ℤ) by simp only [Tail.axis,mem_Icc] at ha;rcases abs_choice a with h₀|h₀ <;> omega)
  linarith only [h₁,h a ha t he,abs_sub_abs_le_abs_sub (τ t) a, Nat.cast_nonneg (α:=ℝ) m]

theorem NearbyClock.apart (h : NearbyClock τ m) (hm : 16 ≤ m)
    (ha : a ∈ Tail.axis (m/2)) (hb : b ∈ Tail.axis (m/2)) (hab : a+(m/2:ℕ) ≤ b)
    {i l : ℤ} (hi : i ∈ interval a (m/8)) (hl : l ∈ interval b (m/8)) :
    1/8 ≤ |τ i/m-τ l/m| := by
  have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hh : (m:ℝ)-1 ≤ 2*((b:ℝ)-a) := by
    exact_mod_cast (show (m:ℤ)-1 ≤ 2*(b-a) by omega)
  have hn : (16:ℝ) ≤ m := by exact_mod_cast hm
  rw [← sub_div,abs_div,abs_of_pos hp,le_div_iff₀ hp]
  apply le_trans _ (neg_le_abs (τ i-τ l))
  linarith only [hn,hh,(abs_le.mp (h a ha i hi)).2,(abs_le.mp (h b hb l hl)).1]

theorem Generous.blocks (hg : Generous R w) (hb : Base R w) (S : Scene R w u τ J)
    (ht : Row.Trend τ 1) (full : S.Full) (hk : ∃ t, heavy R k w t) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∃ L : Finset J,
      (∀ j, j ∈ L ↔ j ∈ large S k ∧ |τ (S.tag j)| ≤ m) ∧
      SeparatedBlocks (τ ∘ S.tag) L m β γ := by
  obtain ⟨D,hD,hd⟩ := hg.temporal k hk
  refine ⟨1/D,1/8,by positivity,by norm_num,?_⟩
  filter_upwards [hd,nearby_clock ht,eventually_ge_atTop 16] with m hm hc hn
  let L := (S.finite ht (large S k) m).toFinset
  have hL : ∀ j, j ∈ L ↔ j ∈ large S k ∧ |τ (S.tag j)| ≤ m :=
    fun j => Set.Finite.mem_toFinset _
  let A := fun a => visits (labels R k) w m a
  let C := fun a => S.selected (A a)
  have hC (a : ℤ) (ha : a ∈ Tail.axis (m/2)) :
      C a ⊆ L ∧ 1/(D:ℝ)*m ≤ ((C a).card:ℝ) := by
    constructor
    · intro j hj
      obtain ⟨he,hr⟩ := mem_filter.mp ((S.mem_selected _ _).mp hj)
      exact (hL j).mpr ⟨hr,hc.bound ha he⟩
    have he : (C a).card = (A a).card :=
      full.selected_eq fun _ hi => heavy.live (mem_filter.mp hi).2 hb
    rw [he,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hm a ha
  have hsep (a b : ℤ) (ha : a ∈ Tail.axis (m/2)) (hb : b ∈ Tail.axis (m/2))
      (hab : a+(m/2:ℕ) ≤ b) {i l : J} (hi : i ∈ C a) (hl : l ∈ C b) :
      1/8 ≤ |τ (S.tag i)/m-τ (S.tag l)/m| :=
    hc.apart hn ha hb hab (mem_filter.mp ((S.mem_selected _ _).mp hi)).1
      (mem_filter.mp ((S.mem_selected _ _).mp hl)).1
  let r : ℤ := (m/2:ℕ)
  have h₁ : -r ∈ Tail.axis (m/2) := by simp only [r,Tail.axis,mem_Icc];omega
  have h₂ : (0:ℤ) ∈ Tail.axis (m/2) := by simp only [Tail.axis,mem_Icc];omega
  have h₃ : r ∈ Tail.axis (m/2) := by simp only [r,Tail.axis,mem_Icc];omega
  refine ⟨L,hL,C (-r),C 0,C r,(hC _ h₁).1,(hC _ h₂).1,(hC _ h₃).1,
    (hC _ h₁).2,(hC _ h₂).2,(hC _ h₃).2,?_⟩
  intro i hi j hj l hl
  unfold r at *
  exact ⟨hsep _ _ h₁ h₂ (by omega) hi hj,hsep _ _ h₁ h₃ (by omega) hi hl,
    hsep _ _ h₂ h₃ (by omega) hj hl⟩

end Lift30.Second
