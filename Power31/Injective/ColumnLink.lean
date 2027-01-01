/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandEdges

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Second

namespace Column
variable {L : ℝ} {d m n K : ℕ} {t a b : ℤ}

abbrev row (x : State B) (t : ℤ) := (system B).root x t 0

def link (L : ℝ) (x : State B) (i j : ℤ) :=
  i ∈ people x L ∧ j ∈ people x L ∧ (system B).Swap x 0 i j

def scale (L : ℝ) (x : State B) (i : ℤ) := velocity x i/L

def part (L : ℝ) (i : ℤ) := {x : State B | ∃ j, link L x i j}
def parts (L : ℝ) (x : State B) (m : ℕ) := Rank.badSet (part L) x m

def Safe (L : ℝ) (K : ℕ) (x : State B) (i : ℤ) :=
  ∀ j, link L x i j → i-j ∈ Tail.axis K ∧ level K ≤ |scale L x i-scale L x j|
def unsafeAt (L : ℝ) (K : ℕ) (i : ℤ) := {x : State B | ¬Safe L K x i}

theorem row_row (x : State B) (s t : ℤ) :
    row (row x s) t = row x (s+t) := by rw [row,row,row,(system B).root_root,add_zero]

theorem row_zero (x : State B) : row x 0 = x := by
  rw [row,Flow.root,(system B).space.zero,(system B).time.zero]

theorem link.symm (h : link L x i k) : link L x k i :=
  ⟨h.2.1,h.1,(system B).swap_symm h.2.2⟩

theorem link.ne (h : link L x i k) : i ≠ k := (system B).swap_ne h.2.2

theorem link.join (h : link L x i j) (h' : link L x k j) (hx : Drawn x) (hne : i ≠ k) :
    link L x i k := ⟨h.1,h'.1,hx.clique h.symm.2.2 h'.symm.2.2 hne⟩

theorem link_row (x : State B) (t i k : ℤ) :
    link L (row x t) ((system B).rank x t i) ((system B).rank x t k) ↔
    i ∈ people x L ∧ k ∈ people x L ∧ (system B).Swap x t i k := by
  have he := (system B).swap_root x t 0 0 i k
  have hs := velocity_root x t 0 i
  have hs' := velocity_root x t 0 k
  simp only [sub_zero,add_zero] at he hs hs'
  simp only [link,people,row,Set.mem_ofPred_eq,he,hs,hs']

theorem scale_row (x : State B) (t i : ℤ) :
    scale L (row x t) ((system B).rank x t i) = scale L x i := by
  have he := velocity_root x t 0 i
  simp only [sub_zero] at he
  rw [scale,row,he,scale]

theorem link_space (x : State B) (a i k : ℤ) :
    link L ((system B).space.move a x) i k ↔ link L x (i+a) (k+a) := by
  have he := (system B).swap_root x 0 a 0 (i+a) (k+a)
  simp only [Flow.root,(system B).time.zero,(system B).initial,add_sub_cancel_right,
    add_zero] at he
  simp only [link,people,Set.mem_ofPred_eq,he,velocity_space]

theorem part_space (x : State B) (a i : ℤ) :
    (system B).space.move a x ∈ part L i ↔ x ∈ part L (i+a) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,(link_space ..).mp hj⟩
  rintro ⟨j,hj⟩
  exact ⟨j-a,(link_space ..).mpr (by rw [sub_add_cancel]; exact hj)⟩

theorem safe_space (x : State B) (a i : ℤ) :
    Safe L K ((system B).space.move a x) i ↔ Safe L K x (i+a) := by
  simp only [Safe,link_space,scale,velocity_space]
  constructor
  · intro h j hj
    have hh := h (j-a) (by rw [sub_add_cancel]; exact hj)
    rw [sub_add_cancel,show i-(j-a) = i+a-j by omega] at hh
    exact hh
  intro h j hj
  simpa only [add_sub_add_right_eq_sub] using h (j+a) hj

theorem Safe.mono (h : Safe L K x i) (hn : K ≤ n) : Safe L n x i :=
  fun j hj => ⟨on_axis.mpr ((on_axis.mp (h j hj).1).trans hn),
    (level_anti hn).trans (h j hj).2⟩

theorem safe_eventually (h : Intact x) (L : ℝ) (i : ℤ) :
    ∀ᶠ K : ℕ in atTop, Safe L K x i := by
  have hf : {k | link L x i k}.Finite :=
    (h.finite_partners 0 i).subset (fun _ hk => hk.2.2)
  apply hf.eventually_all.mpr
  intro k hk
  change link L x i k at hk
  have hp : 0 < |scale L x i-scale L x k| :=
    abs_pos.mpr (sub_ne_zero.mpr (show along x L ⟨i,hk.1⟩ ≠ along x L ⟨k,hk.2.1⟩ from
      (h.along_injective L).ne (fun e => hk.ne (congrArg Subtype.val e))))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/|scale L x i-scale L x k|)
  filter_upwards [eventually_ge_atTop (i-k).natAbs,eventually_ge_atTop n] with K hi hK
  refine ⟨on_axis.mpr hi,(level_anti hK).trans ?_⟩
  rw [level,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  rw [div_lt_iff₀ hp] at hn
  linarith

end Column
end Drawing
end Directions.BandGap.Lift.Rank.Wild
