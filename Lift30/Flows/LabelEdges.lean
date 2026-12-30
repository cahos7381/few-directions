/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LabelStationary
public import Lift30.Flows.LabelSupply

/-!
# Recovering the actual particles at each bright site
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {t a i l : ℤ} {k m : ℕ}

theorem light_iff (h : Base R w) :
    w ∈ lights R k t a ↔ swap w t (occupant w t a) (occupant w t (a+1)) ∧
      level k ≤ |R.velocity w (occupant w t a)-R.velocity w (occupant w t (a+1))| := by
  have hi := h.spatial t a (occupant w t a)
  have hl := h.spatial t a (occupant w t (a+1))
  have he := swap_shift w t a 0 (occupant w t a) (occupant w t (a+1))
  rw [rank_occupant,sub_self] at hi
  rw [rank_occupant,add_sub_cancel_left] at hl
  rw [rank_occupant,rank_occupant,sub_self,add_sub_cancel_left,add_zero] at he
  change bright R k (shift (t,a) w) ↔ _
  rw [bright,(flow K).site_iff,hi,hl]
  exact and_congr he Iff.rfl

theorem Base.light_of_lower (h : Base R w) (he : swap w t i l) (hi : rank w t i < rank w t l) :
    ∃ k, w ∈ lights R k t (rank w t i) := by
  have hh : 0 < |R.velocity w i-R.velocity w l| :=
    abs_pos.mpr (sub_ne_zero.mpr (h.speeds.ne ((flow K).swap_ne he)))
  obtain ⟨k,hk⟩ := exists_nat_gt (1/|R.velocity w i-R.velocity w l|)
  refine ⟨k,?_⟩
  have hl : rank w t l = rank w t i + 1 := ((flow K).swap_left he hi).1
  rw [light_iff h,← hl,occupant_rank,occupant_rank]
  refine ⟨he,(div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hh).mp (by linarith)

theorem Generous.active_heavy (hg : Generous R w) (hb : Base R w) (ht : R.activity w t = 1) :
    ∃ k, heavy R k w t := by
  obtain ⟨i,l,he⟩ := (hb.live t).mp ht
  rcases lt_or_gt_of_ne (((flow K).bij w t).injective.ne ((flow K).swap_ne he)) with h|h
  · obtain ⟨_,ha⟩ := hb.light_of_lower he h
    exact hg.thick ha
  obtain ⟨_,ha⟩ := hb.light_of_lower he.symm h
  exact hg.thick ha

theorem heavy.live (h : heavy R k w t) (hb : Base R w) : R.activity w t = 1 := by
  have he := h (k+1) le_rfl
  have hn : (badSet (lights R k t) w (k+1)).Nonempty := by
    rw [← card_pos]
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at he
    omega
  obtain ⟨a,ha⟩ := hn
  exact (hb.live t).mpr ⟨_,_,((light_iff hb).mp (mem_filter.mp ha).2).1⟩

theorem heavy.many (h : heavy R k w t) (hb : Base R w)
    (hm : k+1 ≤ m) (ht : t ∈ Tail.axis (2*m)) :
    ∃ A : Finset ℤ, A ⊆ Tail.axis (4*m) ∧ level k * m ≤ (A.card:ℝ) ∧
      ∀ i ∈ A, ∃ l ∈ Tail.axis (4*m), swap w t i l ∧
        level k ≤ |R.velocity w i - R.velocity w l| := by
  let X := badSet (lights R k t) w m
  refine ⟨X.image (occupant w t),?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have hh := occupant_bound w ht (show a ∈ Tail.axis m from (mem_filter.mp ha).1)
    simp only [Tail.axis,mem_Icc] at hh ⊢
    omega
  · rw [card_image_of_injective _ (occupant_injective ..),level,div_mul_eq_mul_div,one_mul,
      div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast h m hm
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb'⟩ := mem_filter.mp ha
  refine ⟨_,?_,(light_iff hb).mp hb'⟩
  have hh := occupant_bound w ht (show a+1 ∈ Tail.axis (m+1) by
    simp only [Tail.axis,mem_Icc] at ha ⊢;omega)
  simp only [Tail.axis,mem_Icc] at hh ⊢
  omega

theorem Row.Trend.guard {τ : ℤ → ℝ} (h : Row.Trend τ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℤ, |τ j| ≤ m → j ∈ Tail.axis (2*m) := by
  filter_upwards [h.detect,eventually_gt_atTop 0] with m hm hp j hj
  have hl : (0:ℝ) < m := by positivity
  apply hm
  rw [abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  linarith

variable {J : Type*} {u τ : ℤ → ℝ}

def large (S : Scene R w u τ J) (k : ℕ) : Set J := {j | heavy R k w (S.tag j)}

theorem large_rich (hb : Base R w) (S : Scene R w u τ J) (ht : Row.Trend τ 1) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ j ∈ large S k, |τ (S.tag j)| ≤ m →
      ∃ A : Finset ℤ, A ⊆ Tail.axis (4*m) ∧ level k * m ≤ (A.card:ℝ) ∧
        ∀ i ∈ A, ∃ l ∈ Tail.axis (4*m), swap w (S.tag j) i l ∧
          level k ≤ |R.velocity w i - R.velocity w l| := by
  filter_upwards [Row.Trend.guard ht,eventually_ge_atTop (k+1)] with m hm hp j hj hh
  exact heavy.many hj hb hp (hm _ hh)

theorem large_meeting (hb : Base R w) (S : Scene R w u τ J) (ht : Row.Trend τ 1) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ∈ large S k, M < |τ (S.tag j)| → ∃ p q,
      level k ≤ |R.velocity w p - R.velocity w q| ∧ swap w (S.tag j) p q ∧
        |u p - τ (S.tag j)*R.velocity w p| ≤ 8*|τ (S.tag j)| := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((large_rich hb S ht k).and
    (S.trend.uniform tendsto_id 4 (show (0:ℝ) < 1 by norm_num)))
  refine ⟨max 3 N,by positivity,?_⟩
  intro j hj hh
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hh
  let m := ⌈|τ (S.tag j)|⌉₊
  have h₃ : |τ (S.tag j)| ≤ (m:ℝ) := Nat.le_ceil _
  have h₄ : (m:ℝ) < |τ (S.tag j)| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
  have h₅ : N ≤ m := by exact_mod_cast (h₂.trans_le h₃).le
  obtain ⟨hr,hu⟩ := hN m h₅
  obtain ⟨A,ha,hs,he⟩ := hr j hj h₃
  have hpos : (0:ℝ) < m := by linarith
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos (level_pos k) hpos).trans_le hs))
  obtain ⟨q,_,he',hgap⟩ := he p hp
  refine ⟨p,q,hgap,he',?_⟩
  have ha' := ha hp
  have hp' := hu p ha'
  rw [id_eq,mul_one,one_mul] at hp'
  have hpr : |(p:ℝ)| ≤ 4*m := by
    exact_mod_cast (show |p| ≤ (4:ℤ)*m by
      rw [abs_le];simp only [Tail.axis,mem_Icc] at ha';omega)
  have hv : |τ (S.tag j)*R.velocity w p| ≤ |τ (S.tag j)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb.bounded _)
  apply (abs_sub _ _).trans
  linarith only [hpr,hp',hv,h₁,h₄,abs_sub_abs_le_abs_sub (u p) (p:ℝ)]

end Lift30.Second

