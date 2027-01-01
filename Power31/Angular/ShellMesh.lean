/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.ShellPacking

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {T : Table} {g d : ℕ → ℝ} {a n J : ℕ} {r K θ α β W : ℝ}

/-- Two positive-mass pieces separated in physical space, with controlled
ratio of total size to separating gap. -/
def Seed (T : Table) (a n : ℕ) (β W : ℝ) :=
  ∃ g : ℕ → ℝ, Axis T g ∧ ∃ D : ℝ, 0 < D ∧ D ≤ W ∧
    β ≤ share a n g (-D) 0 ∧ β ≤ share a n g D (512*D)

theorem mesh_mono {M : ℕ} (hd : 0 < d 0)
    (h : ∀ i < M, 512*d i < d (i+1)) :
    ∀ i j, i ≤ j → j ≤ M → 0 < d i ∧ d i ≤ d j := by
  have hp : ∀ i ≤ M, 0 < d i := by
    intro i
    induction i with
    | zero => exact fun _ => hd
    | succ i ih =>
      intro hi
      exact lt_trans (mul_pos (by norm_num) (ih (by omega))) (h i hi)
  intro i j hi hj
  refine ⟨hp i (by omega),?_⟩
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    linarith only [hp j (by omega),h j hj,ih (by omega)]

theorem Transfers.mesh (h : Transfers T a n K θ) (hg : Axis T g)
    (hK : 0 ≤ K) (hr : 0 < r) (ha : θ ≤ β) (hb : β ≤ α)
    (hn : K < J * α) (hc : α ≤ share a n g (-r) 0)
    (h₀ : r ≤ d 0) (hd : ∀ j ≤ 2*J+1, d j ≤ W)
    (hm : ∀ j < 2*J+1, β ≤ share a n g (d j) (d (j+1)))
    (hw : ∃ i, a ≤ i ∧ i ≤ a+n ∧ d (2*J+1) ≤ g i) : Seed T a n β W := by
  by_cases he : ∃ j < 2*J+1, r ≤ d j ∧ d (j+1) ≤ 512*d j
  · obtain ⟨j,hj,hj',hu⟩ := he
    exact ⟨g,hg,d j,hr.trans_le hj',hd _ hj.le,
      hb.trans (hc.trans (share_sub (neg_le_neg hj') le_rfl)),
      (hm j hj).trans (share_sub le_rfl hu)⟩
  have hv : ∀ j ≤ 2*J+1, r ≤ d j := by
    intro j
    induction j with
    | zero => exact fun _ => h₀
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have hh' : 512*d j < d (j+1) := lt_of_not_ge fun hz => he ⟨j,hj,hh,hz⟩
      linarith
  have hs : ∀ j < 2*J+1, 512*d j < d (j+1) :=
    fun j hj => lt_of_not_ge fun hz => he ⟨j,hj,hv j hj.le,hz⟩
  have hmono := mesh_mono (hr.trans_le h₀) hs
  exfalso
  apply hn.not_ge
  refine h.packing (L:=fun i => d (2*i+1)) (U:=fun i => d (2*i+2))
    hg hK hr.le (ha.trans hb) hc ?_ ?_ ?_ ?_
  · intro i hi
    have hh := hs (2*i) (by omega)
    have hl := hv (2*i) (by omega)
    constructor <;> linarith only [hr,hh,hl]
  · intro i hi
    obtain ⟨p,hp,hp',hg'⟩ := hw
    refine ⟨p,hp,hp',?_⟩
    have h₁ := hs (2*i+2) (by omega)
    have h₂ := (hmono (2*i+3) (2*J+1) (by omega) le_rfl).2
    linarith only [hr,hv (2*i+2) (by omega),h₁,h₂,hg']
  · intro i hi
    exact ha.trans (hm (2*i+1) (by omega))
  intro i j hij hj
  exact (hs (2*i+2) (by omega)).le.trans (hmono _ (2*j+1) (by omega) (by omega)).2

end Directions.BandGap.Lift.Polar
