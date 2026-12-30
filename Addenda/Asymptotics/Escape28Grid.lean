module

public import Addenda.Asymptotics.Escape28Diagonal

/-!
# Connecting a deterministic grid in intercept coordinates to internal directions
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal Classical

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {k : ℕ} {a c d x y l r s w : ℝ} {p q o : Plane} {A : Set Plane}

def index (c d : ℝ) (k : ℕ) (x : ℝ) := ⌈(x-(c-d/2))/(d/k)⌉₊

def start (c d : ℝ) (k i : ℕ) := c-d/2+((i:ℝ)-1)*(d/k)

theorem index_meas (c d : ℝ) (k : ℕ) : Measurable (index c d k) := by
  exact (Nat.ceil_mono (R := ℝ)).measurable.comp
    (show Measurable (fun x : ℝ => (x-(c-d/2))/(d/k)) by fun_prop)

theorem index_mono (c : ℝ) (hd : 0 < d) (k : ℕ) : Monotone (index c d k) := by
  intro x y h
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith : x-(c-d/2) ≤ y-(c-d/2))
    (show 0 ≤ d/k by positivity))

theorem index_mem (hd : 0 < d) (hk : 0 < k) (hx : |x-c| < d/2) :
    index c d k x ∈ Finset.Icc 1 k := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  have hp : 0 < d/k := by positivity
  rw [Finset.mem_Icc,index,Nat.ceil_le,div_le_iff₀ hp,
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  refine ⟨Nat.lt_ceil.mpr ?_,by linarith⟩
  rw [Nat.cast_zero]
  exact div_pos (by linarith) hp

theorem index_cell (hd : 0 < d) (hk : 0 < k) (hx : |x-c| < d/2) {i : ℕ}
    (hi : index c d k x = i) : x ∈ Ioc (start c d k i) (start c d k i + d/k) := by
  have hp : 0 < d/k := by positivity
  have h₁ : 0 < x-(c-d/2) := by linarith [(abs_lt.mp hx).1]
  have h₂ := Nat.le_ceil ((x-(c-d/2))/(d/k))
  have h₃ := Nat.ceil_lt_add_one (div_pos h₁ hp).le
  unfold index at hi
  rw [hi,div_le_iff₀ hp] at h₂
  rw [hi,← sub_lt_iff_lt_add,lt_div_iff₀ hp] at h₃
  unfold start
  exact ⟨by linarith,by linarith⟩

def spanWidth (l r d : ℝ) := 6*(r-l)/side d

theorem spanWidth_pos (hl : l < r) (d : ℝ) : 0 < spanWidth l r d :=
  div_pos (by linarith) (side_pos d)

def grid (l r : ℝ) (o : Plane) (k : ℕ) (p : Plane) :=
  (index (intercept l o) (spanWidth l r r) k (intercept l p),
   index (intercept r o) (spanWidth l r l) k (intercept r p))

theorem grid_meas (l r : ℝ) (o : Plane) (k : ℕ) : Measurable (grid l r o k) :=
  ((index_meas _ _ _).comp (intercept_measurable _)).prodMk
    ((index_meas _ _ _).comp (intercept_measurable _))

theorem grid_cross (hl : l < r) (hd : (grid l r o k p).1+(grid l r o k p).2 =
    (grid l r o k q).1+(grid l r o k q).2) (hn : grid l r o k p ≠ grid l r o k q) :
    crosses l r p q := by
  have hm : (grid l r o k p).1 ≠ (grid l r o k q).1 := fun he =>
    hn (Prod.ext he (by omega))
  have h₁ := index_mono (intercept l o) (spanWidth_pos hl r) k
  have h₂ := index_mono (intercept r o) (spanWidth_pos hl l) k
  rcases lt_or_gt_of_ne hm with h|h
  · have hh : (grid l r o k q).2 < (grid l r o k p).2 := by omega
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (lt_of_not_ge (fun h' => h.not_ge (h₁ h'))).le)
      (sub_nonneg.mpr (lt_of_not_ge (fun h' => hh.not_ge (h₂ h'))).le)
  have hh : (grid l r o k p).2 < (grid l r o k q).2 := by omega
  exact mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (lt_of_not_ge (fun h' => h.not_ge (h₁ h'))).le)
    (sub_nonpos.mpr (lt_of_not_ge (fun h' => hh.not_ge (h₂ h'))).le)

def InGrid (l r : ℝ) (o p : Plane) :=
  |intercept l p-intercept l o| < spanWidth l r r/2 ∧
  |intercept r p-intercept r o| < spanWidth l r l/2

theorem inside_grid (hp : p ∈ disk a) (ho : o ∈ disk a) (hl : l < r)
    (hc : (1+l*r)*((intercept l p-intercept l o)*(intercept r p-intercept r o)) ≤ 0) :
    InGrid l r o p := by
  obtain ⟨h₁,h₂⟩ := span_box hp ho hl hc
  unfold InGrid spanWidth
  constructor
  · exact h₁.trans_eq (by ring)
  · exact h₂.trans_eq (by ring)

theorem grid_cap (a : ℝ) (hk : 0 < k) (hl : l < r) (hg : ∀ p ∈ A, InGrid l r o p) (i : ℕ × ℕ) :
    (plane a).real (part A (grid l r o k) i) ≤
      2/π*((r-l)⁻¹*(spanWidth l r r/k*(spanWidth l r l/k))) := by
  have h₁ := spanWidth_pos hl r
  have h₂ := spanWidth_pos hl l
  apply le_trans _ (cell_cap hl (by positivity) (by positivity) a
    (start (intercept l o) (spanWidth l r r) k i.1) (start (intercept r o) (spanWidth l r l) k i.2))
  refine measureReal_mono ?_
  rintro p ⟨hp,hi⟩
  change grid l r o k p = i at hi
  exact ⟨index_cell h₁ hk (hg p hp).1 (congrArg Prod.fst hi),
    index_cell h₂ hk (hg p hp).2 (congrArg Prod.snd hi)⟩

end Directions.BandGap.Escape28.Radial
