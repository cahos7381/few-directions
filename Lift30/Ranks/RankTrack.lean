/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankUnbounded

/-!
# Both time directions give the same comparison problem
-/

@[expose] public section
noncomputable section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x u τ v : ℤ → ℝ}

def Diagram.rev (d : Diagram) : Diagram where
  rank j i := -d.rank (-j) (-i)
  hit i k := -d.hit (-i) (-k)-1
  bij j := by
    have hneg : Bijective (Neg.neg : ℤ → ℤ) := neg_involutive.bijective
    exact hneg.comp ((d.bij (-j)).comp hneg)
  order := by
    intro l r i k hlr hik
    have he := d.order (neg_le_neg hlr) (show -i ≠ -k by omega)
    simp only [Flip, neg_lt_neg_iff] at he ⊢
    omega

def turn (u : ℤ → ℝ) (i : ℤ) := -u (-i)

def reflect (x : ℤ → ℝ) (i : ℤ) := x (-i)

theorem Diagram.Drifts.rev (hd : d.Drifts v) : d.rev.Drifts (reflect v) := by
  intro i
  have ht := (show Tendsto (fun j => (d.rank j (-i):ℝ)/(j:ℝ)) cofinite (𝓝 (v (-i))) from hd (-i))
  have hn : Injective (Neg.neg : ℤ → ℤ) := neg_involutive.injective
  apply (ht.comp hn.tendsto_cofinite).congr'
  filter_upwards with j
  simp only [Function.comp_apply,Diagram.rev,Int.cast_neg,neg_div,div_neg]

theorem Site.rev {w z ε : ℝ} {N : ℕ} {i : ℤ} (h : Site d x z w ε N (-i)) :
    Site d.rev (reflect x) z w ε N i := by
  refine ⟨h.1,?_⟩
  intro j hj
  have he := h.2 (-j) (by simpa)
  rw [Int.cast_neg,Int.cast_neg,abs_neg] at he
  simp only [Diagram.rev,Int.cast_neg]
  rw [← abs_neg (_ - _ - _),show -(-(d.rank (-j) (-i):ℝ)-i-j*w) =
    (d.rank (-j) (-i):ℝ)- -i- -j*w by ring]
  exact he

theorem Physical.comparison (h : Physical d x u τ v) {j i k : ℤ}
    (hr : d.rank j i < d.rank j k) : u i-u k ≤ (x i-x k)*τ j := by
  rw [h.crossing]
  have hn : i ≠ k := ne_of_apply_ne _ hr.ne
  rcases lt_or_gt_of_ne (h.distinct.ne hn) with he|he
  · exact mul_le_mul_of_nonneg_left (h.seconds (h.drifts.past hr he).le)
      (sub_nonneg.mpr (h.opposite he).le)
  exact mul_le_mul_of_nonpos_left (h.seconds (h.drifts.future hr he))
    (sub_nonpos.mpr (h.opposite he).le)

structure Track (d : Diagram) (x u τ v : ℤ → ℝ) : Prop where
  drifts : d.Drifts v
  opposite : Opposite x v
  position : Monotone u
  seconds : Monotone τ
  origin : τ 0 = 0
  compare : ∀ ⦃j i k⦄, d.rank j i < d.rank j k → u i-u k ≤ (x i-x k)*τ j
  sites : ∀ q : ℤ, ∀ ε : ℝ, 0 < ε → ∃ N, Fills (Site d x (x q) (v q) ε N)

theorem Physical.forward (h : Physical d x u τ v) (hw : Windows d x v) : Track d x u τ v := by
  refine ⟨h.drifts,h.opposite,h.position,h.seconds,h.origin,fun _ _ _ => h.comparison,?_⟩
  intro q ε he
  obtain ⟨N,hN,_⟩ := hw q ε he
  exact ⟨N,hN⟩

theorem Physical.backward (h : Physical d x u τ v) (hw : Windows d x v) :
    Track d.rev (reflect x) (turn u) (turn τ) (reflect v) := by
  refine ⟨h.drifts.rev,fun _ _ hh => h.opposite hh,?_,?_,?_,?_,?_⟩
  · exact fun _ _ he => neg_le_neg (h.position (neg_le_neg he))
  · exact fun _ _ he => neg_le_neg (h.seconds (neg_le_neg he))
  · simp [turn,h.origin]
  · intro j i k hr
    have hh := h.comparison (show d.rank (-j) (-k) < d.rank (-j) (-i) from neg_lt_neg_iff.mp hr)
    unfold turn reflect
    linarith only [hh]
  intro q ε he
  obtain ⟨N,_,hN⟩ := hw (-q) ε he
  exact ⟨N,hN.mono (fun i hi => Site.rev hi)⟩

end Directions.BandGap.Lift.Rank
