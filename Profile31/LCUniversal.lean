/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.LCMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! The corresponding transcendental law is uniform in the multiplier
and in the choice of any cost satisfying the two test inequalities. -/

open Fibres Real

variable {q : ℂ} {price : Finset ℂ → ℕ}

theorem Test.free {A : Finset ℂ} (hf : Test q price) (ht : Transcendental ℚ q)
    (ha : 2≤A.card) (hl : 1≤log (log A.card)) :
    (A.card:ℝ)*(log (log A.card)-log (log (log A.card))-2-log 4) ≤
      (price A:ℝ)*log A.card := by
  obtain ⟨⟨_,hq,hd⟩,t,hn,hs⟩ := hf.lower A ha
  obtain ⟨he,hu⟩ := normalized (card_pos.mp (by omega)) hq hn hd hs (of_transcendental ht _)
  have hk : 1<(A.card:ℝ) := by exact_mod_cast (show 1<A.card by omega)
  exact Fibres.inverse hk hl (Nat.cast_pos.mpr he) (by norm_num) hu

theorem free_interval :
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℂ) (f : Finset ℂ → ℕ), Transcendental ℚ q → Test q f →
      ∀ mark : Bool,
      let y := (leastLoss f k mark:ℝ)*log k/((k:ℝ)*log (log k))
      1-(log (log (log k))+(2+log 4))/log (log k) ≤ y ∧ y ≤ 1+2/log (log k) := by
  filter_upwards [eventually_ge_atTop 2,loglog_top.eventually (eventually_ge_atTop 1),
    mismatch_upper_sharp_nonzero (by norm_num : (0:ℝ)<1)] with k hk hl hu q f ht hf mark
  have hp : 0<log (log k) := zero_lt_one.trans_le hl
  have hk' : 0<(k:ℝ) := by positivity
  have hn : 0<log k := log_pos (by exact_mod_cast (show 1<k by omega))
  dsimp only
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · obtain ⟨A,⟨ha,_⟩,he⟩ := test_attained f hk mark
    have hv := hf.free ht (A:=A) (by omega) (by rw [ha];exact hl)
    rw [ha,he] at hv
    convert hv using 1
    field_simp
    ring
  obtain ⟨A,h₀,h₁,ha,hb⟩ := hu q ht.ne_zero
  have hc := (least_le f mark ha h₀ h₁).trans (hf.upper _ h₀ h₁)
  rw [mismatch,←add_assoc] at hc
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hn.le).trans (hb.trans_eq ?_)
  field_simp
  ring

theorem free_limit (q : ℕ → ℂ) (f : ℕ → Finset ℂ → ℕ)
    (h : ∀ᶠ k in atTop, Transcendental ℚ (q k) ∧ Test (q k) (f k)) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss (f k) k (mark k):ℝ)*log k/((k:ℝ)*log (log k)))
      atTop (nhds 1) := by
  have hl : Tendsto (fun k : ℕ => 1-(log (log (log k))+(2+log 4))/log (log k))
      atTop (nhds 1) := by
    have ha : Tendsto (fun k : ℕ => log (log (log k))/log (log k)) atTop (nhds 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp loglog_top
    have hb : Tendsto (fun k : ℕ => (2+log 4)/log (log k)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop loglog_top
    simpa only [add_div,add_zero,sub_zero] using (ha.add hb).const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl normalized_upper
  · filter_upwards [free_interval,h] with k hk ht
    exact (hk _ _ ht.1 ht.2 _).1
  filter_upwards [free_interval,h] with k hk ht
  exact (hk _ _ ht.1 ht.2 _).2

theorem triangle_free (q : ℕ → ℂ) (h : ∀ᶠ k in atTop, Transcendental ℚ (q k))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => relative (triangle (q k)) k (mark k)) atTop (nhds 1) :=
  free_limit q (fun k A => excess A (triangle (q k)))
    (h.mono fun _ ht => ⟨ht,triangle_law ht.ne_zero⟩) mark

end LocalSize

end ComplexGap

end Directions.Critical
