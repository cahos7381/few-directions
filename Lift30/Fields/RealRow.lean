/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.RatioObstruction
public import Lift30.Flows.VariationCalibrate
public import Lift30.Flows.SupplyFrame

/-!
# Reading bounded collinearity from finite samples
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap MeasureTheory Topology
open _root_.Lift30 (ClockRigidity TangentSupply secTime ratioField)

structure Preliminary (g : Grid ℤ) (v u τ : ℤ → ℝ) : Prop where
  speed : ∀ i, |v i| ≤ 1
  inj : Function.Injective v
  law : ∃ ν : ProbabilityMeasure ℝ, NullSingletonClass (ν : Measure ℝ) ∧
    Tendsto (rankLaw v) atTop (𝓝 ν)
  first : UnitGrowth u
  second : UnitGrowth τ
  hit : ∀ i k, i ≠ k → u k-u i=τ (g.hit i k)*(v k-v i)
  move : ∀ j i, |g.rank j i - i| ≤ |j|+1
  symm : ∀ i j, g.hit i j = g.hit j i

def Readback (g : Grid ℤ) (v u τ : ℤ → ℝ) : Prop :=
  ∃ (V U : ℤ → ℕ → ℝ) (T : Active g → ℕ → ℝ),
    Exact.Drawing atTop v u (time g τ) (meets g) V U T ∧
    ∃ B : ℕ, ∀ i j, (B:ℤ) ≤ |i.val-j.val| → ∀ᶠ n in atTop, T i n ≠ T j n

def BoundedTime (g : Grid ℤ) (τ : ℤ → ℝ) : Prop :=
  ∃ B : ℕ, ∀ i j : Active g, i.val+(B:ℤ) ≤ j.val → time g τ i ≠ time g τ j

variable {g : Grid ℤ} {v u τ : ℤ → ℝ} {i j : ℤ}

theorem Preliminary.flip (h : Preliminary g v u τ) :
    ∀ i j k, meets g i j k → meets g j i k :=
  fun i j _ he => ⟨he.1.symm,(h.symm j i).trans he.2⟩

theorem Preliminary.time_eq (h : Preliminary g v u τ) (hi : i ≠ j) :
    secTime v u i j = time g τ (label g hi) := by
  apply (div_eq_iff (sub_ne_zero.mpr (h.inj.ne hi))).mpr
  change u i-u j = τ (g.hit i j)*(v i-v j)
  linear_combination -h.hit i j hi

theorem Preliminary.unbounded (h : Preliminary g v u τ) (R : ℝ) :
    ∃ j, R < |time g τ j| := by
  obtain ⟨b,_,hb⟩ := h.first.bounds
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*(2*R + |u 0|) + b) 0)
  have h₁ := (max_lt_iff.mp hn).1
  have h₂ := (max_lt_iff.mp hn).2
  have hn' : (0:ℤ) ≠ n := by exact_mod_cast (ne_of_lt h₂)
  refine ⟨label g hn',?_⟩
  change R < |τ (g.hit 0 n)|
  have hd : |u n-u 0| ≤ |τ (g.hit 0 n)| * 2 := by
    rw [h.hit _ _ hn',abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add (h.speed _) (h.speed _)).trans (by norm_num))
  have h₃ := hb n
  rw [Int.cast_natCast,abs_of_pos h₂] at h₃
  have h₄ : |u n| ≤ |u n-u 0|+|u 0| := by
    simpa only [sub_add_cancel] using abs_add_le (u n-u 0) (u 0)
  linarith only [h₁,h₃,h₄,hd]

theorem Preliminary.triple (h : Preliminary g v u τ) :
    ∃ r s z, Exact.Triple (time g τ) r s z := by
  obtain ⟨r,_⟩ := h.unbounded 0
  obtain ⟨s,hs⟩ := h.unbounded |time g τ r|
  obtain ⟨z,hz⟩ := h.unbounded |time g τ s|
  exact ⟨r,s,z,ne_of_apply_ne _ hs.ne,ne_of_apply_ne _ (hs.trans hz).ne,
    ne_of_apply_ne _ hz.ne⟩

theorem Preliminary.same {a b c : ℤ} (h : Preliminary g v u τ)
    (hab : a ≠ b) (hac : a ≠ c)
    (ht : Collinear ℝ ({point v u a,point v u b,point v u c} : Set ℂ)) :
    time g τ (label g hab) = time g τ (label g hac) := by
  have hi := point_injective (u:=u) h.inj
  have hd : det (v a,u a) (v b,u b) (v c,u c) = 0 :=
    (collinear_iff_turn (hi.ne hab) (hi.ne hac)).mp ht
  rw [det_formula h.inj,h.time_eq hab,h.time_eq hac] at hd
  have ha := mul_ne_zero (sub_ne_zero.mpr (h.inj.ne hab.symm))
    (sub_ne_zero.mpr (h.inj.ne hac.symm))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left ha)).symm

theorem Preliminary.line_bound {B : ℕ} (h : Preliminary g v u τ) (ht : ∀ i j : Active g, i.val+(B:ℤ) ≤ j.val → time g τ i ≠ time g τ j) (r : ℕ) :
    LineBound ((ranks r).image (point v u)) (B+1) := by
  intro X hs hx
  let I := (ranks r).filter fun a => point v u a ∈ X
  have he : X ⊆ I.image (point v u) := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs h)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  apply (card_le_card he).trans
  apply card_image_le.trans
  rcases eq_empty_or_nonempty I with hi|⟨a,ha⟩
  · simp [hi]
  rw [← card_erase_add_one ha]
  apply Nat.add_le_add_right
  rcases eq_empty_or_nonempty (I.erase a) with hi|hi
  · simp [hi]
  obtain ⟨b,hb,hl⟩ := exists_min_image (I.erase a) (g.hit a) hi
  let S := Ico (g.hit a b) (g.hit a b+B)
  have hc : S.card = B := by rw [show S = _ from rfl,Int.card_Ico]; omega
  rw [← hc]
  apply card_le_card_of_injOn (g.hit a)
  · intro c hh
    have hab := (mem_erase.mp hb).1.symm
    have hac := (mem_erase.mp hh).1.symm
    have ht' : Collinear ℝ ({point v u a,point v u b,point v u c} : Set ℂ) := by
      apply hx.subset
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp (mem_erase.mp hb).2).2
      have hc' := (mem_filter.mp (mem_erase.mp hh).2).2
      intro p hp
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact mem_Ico.mpr ⟨hl _ hh,lt_of_not_ge fun hn =>
      ht (label g hab) (label g hac) hn (h.same hab hac ht')⟩
  intro i hi j hj heq
  exact g.matching (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm heq

theorem Preliminary.upgrade (h : Preliminary g v u τ) (ht : BoundedTime g τ) :
    RankInput g v u τ := by
  obtain ⟨ν,hn,hν⟩ := h.law
  obtain ⟨B,hB⟩ := ht
  exact RankInput.of_limits h.speed h.inj hν h.first h.second h.hit h.move ⟨B+1,h.line_bound hB⟩

end Directions.BandGap.Lift.Tail
