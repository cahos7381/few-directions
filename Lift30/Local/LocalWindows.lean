module

public import Lift30.Local.LocalStationary

/-!
# Reindexing the finite particle sum by space-time cells

The starting square contains its diagonal, whereas a vacant space-time
cell contributes zero. For pulled-back tests the diagonal vanishes. On
both sides a square of radius N² eventually contains the entire support.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

def largeSquare (N : ℕ) : Finset (ℤ × ℤ) := intWindow N N ×ˢ intWindow N N

def CrossingRow.cell (r : CrossingRow) (p : ℤ × ℤ) : ℤ × ℤ :=
  (r.rank p.1 (r.label p.1 p.2),r.label p.1 p.2)

structure CrossingRow.Schedule (r : CrossingRow) where
  pair : ℤ × ℤ → ℤ × ℤ
  cover : ∀ p : ℤ × ℤ, p.1 ≠ p.2 → pair (r.cell p) = p
  valid : ∀ a, (pair a).1 ≠ (pair a).2 → r.cell (pair a) = a

variable {r : CrossingRow}

def CrossingRow.schedule (r : CrossingRow)
    (hr : ∀ k, Function.Injective (fun i => r.rank i k))
    (hpartner : ∀ i j l, i ≠ j → i ≠ l → r.label i j = r.label i l → j = l) :
    r.Schedule := by
  classical
  let P (a p : ℤ × ℤ) : Prop := p.1 ≠ p.2 ∧ r.cell p = a
  let f (a : ℤ × ℤ) := if h : ∃ p, P a p then h.choose else (0,0)
  refine ⟨f,?_,?_⟩
  · intro p hp
    have h : ∃ q, P (r.cell p) q := ⟨p,hp,rfl⟩
    dsimp only [f]
    rw [dite_eq_left h]
    have he := h.choose_spec.2
    have hl : r.label h.choose.1 h.choose.2 = r.label p.1 p.2 := congrArg Prod.snd he
    have hf : r.rank h.choose.1 (r.label h.choose.1 h.choose.2) =
        r.rank p.1 (r.label p.1 p.2) := congrArg Prod.fst he
    rw [hl] at hf
    have hi : h.choose.1 = p.1 := hr _ hf
    refine Prod.ext hi (hpartner p.1 _ _ ?_ hp ?_)
    · rw [← hi]
      exact h.choose_spec.1
    rw [hi] at hl
    exact hl
  intro a
  by_cases h : ∃ p, P a p
  · simp only [f,dite_eq_left h]
    exact fun _ => h.choose_spec.2
  simp only [f,dite_eq_right h,ne_eq,not_true_eq_false,false_implies]

variable {ι F Z : Type*} {l : Filter ι} {N : ι → ℕ}

def CrossingRow.Schedule.cellValue (q : r.Schedule) (V : ℤ → F) (M : ℕ)
    (S : ℤ → Z) (G : RankTest (Marks F) Z) (a : ℤ × ℤ) : ℝ :=
  if (q.pair a).1 = (q.pair a).2 then 0 else
    (G ((((a.1:ℝ)/M,(a.2:ℝ)/M),r.marks V (q.pair a)),S a.2) : ℝ)

def CrossingRow.Schedule.cellSum (q : r.Schedule) (V : ℤ → F)
    (N : ι → ℕ) (S : ι → ℤ → Z) (n : ι) (G : RankTest (Marks F) Z) : ℝ :=
  (∑ a ∈ largeSquare (N n), q.cellValue V (N n) (S n) G a)/(N n:ℝ)^2

theorem CrossingRow.Schedule.record (q : r.Schedule) (V : ℤ → F) (M : ℕ)
    (S : ℤ → Z) (G : RankTest (Marks F) Z) (p : ℤ × ℤ) (hp : p.1 ≠ p.2) :
    q.cellValue V M S G (r.cell p) = (G (r.event V M S p):ℝ) := by
  rw [cellValue,q.cover p hp,ite_eq_right hp]
  rfl

variable [MetricSpace F] [MetricSpace Z] {V : ℤ → F} {S : ι → ℤ → Z}
    {Y : ι → ℤ × ℤ → Z} {d : F → F → Z → Z}

theorem CrossingRow.Schedule.sum_cells (q : r.Schedule)
    (ht : Tendsto N l atTop) (V : ℤ → F) (S : ι → ℤ → Z)
    {G : RankTest (Marks F) Z} (hs : HasCompactSupport G)
    (hgate : ∀ p, G p ≠ 0 → p.1.2.1.1 ≠ p.1.2.2.1) :
    ∀ᶠ n in l, r.eventSum V N S (largeSquare ∘ N) n G = q.cellSum V N S n G := by
  obtain ⟨H,hH,hm⟩ := marked_coordinates_bounded hs
  have ht' : Tendsto (fun n => (N n:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht'.eventually (eventually_ge_atTop (2*H+1))] with n hn hlarge
  let f (p : ℤ × ℤ) := (G (r.event V (N n) (S n) p):ℝ)
  have hk (p : ℤ × ℤ) (hp : f p ≠ 0) :
      p.1 ≠ p.2 ∧ r.cell p ∈ largeSquare (N n) ∧ p ∈ largeSquare (N n) := by
    have hne : G (r.event V (N n) (S n) p) ≠ 0 := fun h =>
      hp (by simp only [f,h,NNReal.coe_zero])
    obtain ⟨h₁,h₂⟩ := hm _ (subset_tsupport _ hne)
    obtain ⟨ha,hb⟩ := r.event_bound (i := p.1) (j := p.2) hn h₁ h₂
    have hR := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) (N n))
    have hR' := mul_le_mul_of_nonneg_right (show H ≤ N n by linarith only [hH,hlarge])
      (Nat.cast_nonneg (α := ℝ) (N n))
    simp only [largeSquare,Finset.mem_product,intWindow_mem]
    exact ⟨fun he => hgate _ hne (congrArg r.v he),
      ⟨(abs_le_of_normalized hn h₁).trans hR',(abs_le_of_normalized hn h₂).trans hR'⟩,
      ha.trans hR,hb.trans hR⟩
  unfold CrossingRow.eventSum cellSum
  apply congrArg (fun x : ℝ => x/(N n:ℝ)^2)
  apply Finset.sum_bij_ne_zero (fun p _ _ => r.cell p)
  · exact fun p _ hp => (hk p hp).2.1
  · intro p _ hp t _ ht he
    exact (q.cover p (hk p hp).1).symm.trans
      ((congrArg q.pair he).trans (q.cover t (hk t ht).1))
  · intro a _ ha
    have hne : (q.pair a).1 ≠ (q.pair a).2 := fun h => ha (by rw [cellValue,ite_eq_left h])
    have he := q.valid a hne
    have hv := q.record V (N n) (S n) G (q.pair a) hne
    rw [he] at hv
    have hp : f (q.pair a) ≠ 0 := hv.symm.trans_ne ha
    exact ⟨q.pair a,(hk _ hp).2.2,hp,he⟩
  exact fun p _ hp => (q.record _ _ _ _ p (hk p hp).1).symm

theorem CrossingRow.Schedule.match_tests [CompactSpace Z] (q : r.Schedule)
    (hdrift : r.MeanDrift l N) (ht : Tendsto N l atTop) (hn : ∀ n, 0 < N n)
    (hY : ∀ n, ∀ p : ℤ × ℤ, p.1 ≠ p.2 →
      Y n p = d (V p.1) (V p.2) (S n (r.label p.1 p.2))) :
    RankMatch l (fun q : Marks F => q.1.1) (fun q => q.2.1)
      (fun q => d q.1.2 q.2.2) offDiagonal
      (r.startSum V N Y (largeSquare ∘ N)) (q.cellSum V N S) := by
  intro G hg hs hgate
  have hne (p : MarkedPair F Z) (hp : p ∈ tsupport G) : p.1.2.1.1 ≠ p.1.2.2.1 :=
    dist_pos.mp (pos_of_mul_pos_left (hgate p hp) dist_nonneg)
  have hs' := compact_pullback (D := fun q => d q.1.2 q.2.2) continuous_fst.fst
    continuous_snd.fst hs hne
  refine (hdrift.match_tests (P := largeSquare ∘ N) hn hY G hg hs hgate).congr' ?_
  let m := markedMap (fun q : Marks F => q.1.1) (fun q => q.2.1)
    (fun q => d q.1.2 q.2.2)
  filter_upwards [q.sum_cells ht V S hs' (fun p hp => hne (m p) (subset_tsupport _ hp))] with n he
  rw [he]

end Directions.BandGap.Lift
