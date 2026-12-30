module

public import Lift30.Local.LocalAxisTails
public import Lift30.Local.LocalPartnerLog

/-! # Pulling temporal tightness back to the spatial rank window -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Rank

namespace Tail.RankInput

variable {g : Tail.Grid ℤ} {v u τ : ℤ → ℝ} {f a : ℤ → ℝ}

/-- Outside a thin speed neighborhood, the crossing labels with the root
lie in a fixed dilate of the window. Each one is used at most once. -/
theorem trace_tight (hp : RankInput g v u τ) (ha : Tight ranks a)
    (he : ∀ C : ℝ, ∃ B : ℝ, ∀ i, i ≠ 0 → a (g.hit 0 i) ≤ C → f i ≤ B) :
    Tight ranks f := by
  intro q
  obtain ⟨δ,hδ,hv⟩ := hp.diffuse (v 0) (2*q)
  obtain ⟨d,hd⟩ := hp.local_of_separated hδ
  obtain ⟨C,hC⟩ := ha ((d+1)*(2*q))
  obtain ⟨B,hB⟩ := he C
  refine ⟨B,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hC
  filter_upwards [hv,hd,eventually_ge_atTop M] with n hn hg hm
  let W := (ranks n).filter fun i => |v i-v 0| < δ
  let S := (ranks n).filter fun i => B < f i
  let T := (ranks ((d+1)*n)).filter fun j => C < a j
  have hu (i : ℤ) (hi : i ∈ S \ W) : 0 ≠ i ∧ g.hit 0 i ∈ T := by
    obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    have hh := hg (0,i) (mem_product.mpr ⟨mem_Icc.mpr (by omega),hi⟩)
      (fun hc => hnot (mem_filter.mpr ⟨hi,hc⟩))
    have h₁ := mem_Icc.mp hh.2.1
    dsimp only at h₁
    have h₂ : d*n ≤ (d+1)*n := Nat.mul_le_mul_right _ (Nat.le_succ d)
    refine ⟨hh.1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩⟩
    exact lt_of_not_ge fun hle => hf.not_ge (hB i hh.1.symm hle)
  have h₁ : (S \ W).card ≤ T.card := by
    refine card_le_card_of_injOn (g.hit 0) (fun i hi => (hu i hi).2) ?_
    exact fun i hi j hj heq => g.matching (hu i hi).1 (hu j hj).1 heq
  have h₂ : (d+1)*((2*q)*T.card) ≤ (d+1)*(ranks n).card := by
    rw [← mul_assoc]
    apply (hM ((d+1)*n) (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))).trans
    rw [ranks_card,ranks_card,mul_add,mul_one,mul_left_comm,← mul_assoc]
    omega
  have h₃ := (Nat.mul_le_mul_left (2*q) h₁).trans (Nat.le_of_mul_le_mul_left h₂
    (by positivity))
  have h₄ : S.card ≤ (S \ W).card+W.card := card_le_card_sdiff_add_card
  change 2*q*W.card ≤ (ranks n).card at hn
  change q*S.card ≤ (ranks n).card
  linarith only [hn,h₃,Nat.mul_le_mul_left q h₄]

end Tail.RankInput

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E]
  {μ : Measure Ω} {F : Flow Ω} {P : Ω → Profile} {V : Ω → ℤ → E}

theorem LocalRowLaw.horizontal_tight (h : LocalRowLaw F μ P) :
    ∀ᵐ ω ∂μ, AxisTail (fun i => |mateLog F V ω i|) → AxisTail (fun i => ‖V ω i‖) := by
  obtain ⟨_,_,hr⟩ := h.represents
  filter_upwards [h.input,hr.contact] with ω hp hs ha
  apply AxisTail.of_tight
  apply hp.trace_tight ha.tight
  intro C
  refine ⟨Real.exp C + ‖V ω 0‖,?_⟩
  intro i hi he
  have hm := F.mate_eq ((hs _ 0 i).mpr ⟨hi.symm,rfl⟩)
  have ht := (le_abs_self _).trans he
  rw [mateLog,hm] at ht
  have hu : ‖V ω i-V ω 0‖ ≤ Real.exp C := by
    rcases (norm_nonneg (V ω i-V ω 0)).eq_or_lt with h₀|h₀
    · exact h₀.ge.trans (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp h₀).mp ht
  exact (norm_le_norm_sub_add (V ω i) (V ω 0)).trans (add_le_add_left hu _)

end Directions.BandGap.Lift
