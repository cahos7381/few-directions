/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankBracket

/-!
# Comparing a spatial prefix with a deterministic multiple of the clock
-/

@[expose] public section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x u τ v : ℤ → ℝ} {p q : ℤ}

theorem Track.time_unbounded (h : Track d x u τ v) (hu : Tendsto u atTop atTop)
    (hp : v q < v p) : Tendsto τ atTop atTop := by
  let δ := (v p - v q)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hp)
  have hd' : δ < v p-v q := by unfold δ; linarith
  have hw := h.bracket p q hd hd'
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨m,hm⟩ := (hu.eventually (eventually_ge_atTop
    (u p+(x q-x p+δ)*M))).exists
  have hl : Tendsto (fun n : ℕ => (v p-v q-δ)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hd')
  obtain ⟨n,hn,hN⟩ := (hw.and (hl.eventually (eventually_ge_atTop (m:ℝ)))).exists
  obtain ⟨i,k,h₁,_,_,_,h₂,_⟩ := hn
  have hmi : m ≤ i := by exact_mod_cast (hN.trans h₁.le)
  have hB : 0 < x q-x p+δ := add_pos (sub_pos.mpr (h.opposite hp)) hd
  have hc : M ≤ τ n := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hm,h.position hmi,h₂]
  filter_upwards [eventually_ge_atTop (n:ℤ)] with j hj
  exact hc.trans (h.seconds hj)

theorem Physical.time_ends (h : Physical d x u τ v) (hw : Windows d x v)
    (hu : TwoEnds u) : TwoEnds τ := by
  obtain ⟨p,q,hp⟩ : ∃ p q, v q < v p := by
    rcases lt_or_gt_of_ne (h.distinct.ne (show (0:ℤ) ≠ 1 by decide)) with he|he
    · exact ⟨1,0,he⟩
    exact ⟨0,1,he⟩
  refine ⟨(h.forward hw).time_unbounded hu.1 hp,?_⟩
  have hb : Tendsto (turn u) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (hu.2.comp tendsto_neg_atTop_atBot)
  have hp' : reflect v (-q) < reflect v (-p) := by simpa [reflect]
  have hh := (h.backward hw).time_unbounded hb hp'
  simpa only [Function.comp_def,turn,neg_neg] using
    (tendsto_neg_atTop_atBot.comp (hh.comp tendsto_neg_atBot_atTop))

theorem Accurate.near {N : ℕ} {ε : ℝ} (ha : Accurate d p (v q) ε N) (he : 0 < ε)
    (hd : d.Drifts v) : |v p-v q| ≤ 2*ε := by
  obtain ⟨M,hM⟩ := hd.accurate p he
  let n := N+M+1
  have h₁ := abs_le.mp (ha.at_nat (show N ≤ n by omega))
  have h₂ := abs_le.mp (hM.at_nat (show M ≤ n by omega))
  have hn : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hn <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem Track.small_pair (h : Track d x u τ v) (hi : Injective v)
    {r : ℝ} (hr : 0 < r) : ∃ p q, 0 < v p-v q ∧ v p-v q < r := by
  have he : 0 < r/3 := by linarith
  obtain ⟨N,hN⟩ := h.sites 0 _ he
  obtain ⟨n,i,hi',_,_,hs⟩ := (hN 1 2 (by norm_num) (by norm_num)).exists
  have hn : i ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero,one_mul] at hi'
    exact (Nat.cast_nonneg _).not_gt hi'
  have hh := abs_le.mp (hs.near he h.drifts)
  rcases lt_or_gt_of_ne (hi.ne hn) with ht|ht
  · exact ⟨0,i,sub_pos.mpr ht,by linarith only [hh.1,hr]⟩
  exact ⟨i,0,sub_pos.mpr ht,by linarith only [hh.2,hr]⟩

def comparable (u : ℤ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
    c*f n ≤ u n-u 0 ∧ u n-u 0 ≤ C*f n

theorem Track.compare_upper (h : Track d x u τ v) (ht : Tendsto τ atTop atTop)
    {K : ℕ} (hk : 0 < K) (hp : 1 < (v p-v q)*K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, u n-u 0 ≤ C*τ ((K*n:ℕ):ℤ) := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  have hr := (div_lt_iff₀ hK).mpr hp
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr hr)
  have hu : δ < v p-v q := by linarith only [hδ',div_pos zero_lt_one hK]
  have hB := h.bracket p q hδ hu
  have hpos := h.opposite (show v q < v p by linarith)
  have hm : Tendsto (fun n : ℕ => K*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hc := ht.comp (tendsto_natCast_atTop_atTop.comp hm)
  refine ⟨x q-x p+δ+1,by linarith,?_⟩
  filter_upwards [hm.eventually hB,hc.eventually (eventually_ge_atTop (u p-u 0))] with n hn hh
  obtain ⟨i,_,hl,_,_,_,hi,_⟩ := hn
  have hw := (div_lt_iff₀ hK).mp (show 1/(K:ℝ) < v p-v q-δ by linarith)
  have hni : (n:ℤ) ≤ i := by
    push_cast at hl
    have he : (n:ℝ) ≤ i := by
      linarith only [hl,mul_le_mul_of_nonneg_right hw.le (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast he
  simp only [Function.comp_apply] at hh
  linarith only [h.position hni,hh,hi]

theorem Track.compare_lower (h : Track d x u τ v) (ht : Tendsto τ atTop atTop)
    {K : ℕ} (hk : 0 < K) (hp : 0 < v p-v q) (hp' : v p-v q < 1/(K:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*τ ((K*n:ℕ):ℤ) ≤ u n-u 0 := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  have hw := sub_pos.mpr (h.opposite (sub_pos.mp hp))
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hp (lt_min hw (sub_pos.mpr hp')))
  obtain ⟨hd,hx,hu⟩ := (show δ < v p-v q ∧ δ < x q-x p ∧ δ < 1/(K:ℝ)-(v p-v q)
    by simpa only [lt_min_iff] using hδ')
  have hm : Tendsto (fun n : ℕ => K*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hc := ht.comp (tendsto_natCast_atTop_atTop.comp hm)
  let c := (x q-x p-δ)/2
  have hc' : 0 < c := half_pos (sub_pos.mpr hx)
  refine ⟨c,hc',?_⟩
  filter_upwards [hm.eventually (h.bracket p q hδ hd),
    hc.eventually (eventually_ge_atTop ((u 0-u p)/c))] with n hn hh
  obtain ⟨_,i,_,_,_,hl,_,hi⟩ := hn
  have hw := (lt_div_iff₀ hK).mp (show v p-v q+δ < 1/(K:ℝ) by linarith)
  have hin : i ≤ (n:ℤ) := by
    push_cast at hl
    have he : (i:ℝ) ≤ n := by
      linarith only [hl,mul_le_mul_of_nonneg_right hw.le (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast he
  simp only [Function.comp_apply] at hh
  have he := (div_le_iff₀ hc').mp hh
  unfold c at he ⊢
  linarith only [h.position hin,hi,he]

theorem Track.comparable (h : Track d x u τ v) (hi : Injective v)
    (ht : Tendsto τ atTop atTop) : ∃ K : ℕ, 0 < K ∧ comparable u (fun n => τ ((K*n:ℕ):ℤ)) := by
  obtain ⟨p,q,hp,_⟩ := h.small_pair hi zero_lt_one
  obtain ⟨K,hK⟩ := exists_nat_gt (1/(v p-v q))
  have hk : 0 < K := by exact_mod_cast (div_pos zero_lt_one hp).trans hK
  have he := (div_lt_iff₀ hp).mp hK
  rw [mul_comm] at he
  obtain ⟨C,hC,hC'⟩ := h.compare_upper ht hk he
  obtain ⟨i,j,hi',hj'⟩ := h.small_pair hi (div_pos zero_lt_one (show 0 < (K:ℝ) by exact_mod_cast hk))
  obtain ⟨c,hc,hc'⟩ := h.compare_lower ht hk hi' hj'
  exact ⟨K,hk,c,C,hc,hC,hc'.and hC'⟩

end Directions.BandGap.Lift.Rank
