module

public import Directions.Occupancy.Chain
public import Directions.Occupancy.Chart

/-!
# Ordered triples and observers on a convex chain

We use the first 6k points for 2k disjoint triples, and the next k as
observers. Every triple lies strictly to the left of every observer.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {S : Finset ℂ} {x y z t : ℂ} {k : ℕ}

def slope (x y : ℂ) := chart (code (y - x))

theorem slope_symm (x y : ℂ) : slope x y = slope y x := by
  rw [slope, slope, code_sub_swap]

theorem slope_eq (h : x.re < y.re) : slope x y = (y.im - x.im) / (y.re - x.re) := by
  rw [slope, chart_slope (show (y - x).re ≠ 0 from sub_ne_zero.mpr h.ne'), sub_im, sub_re]

theorem slope_code (h : x.re < y.re) : wrap (slope x y) = code (y - x) := by
  rw [slope_eq h]
  exact wrap_slope (show (y - x).re ≠ 0 from sub_ne_zero.mpr h.ne')

theorem det_of_slope_eq (hxy : x.re < y.re) (hzt : z.re < t.re)
    (he : slope x y = slope z t) : det (y - x) (t - z) = 0 :=
  (code_eq_iff_det (sub_ne_zero.mpr (ne_of_apply_ne _ hxy.ne'))
    (sub_ne_zero.mpr (ne_of_apply_ne _ hzt.ne'))).mp
    (by rw [← slope_code hxy, ← slope_code hzt, he])

theorem det_ne_of_slope_ne (hxy : x.re < y.re) (hzt : z.re < t.re)
    (he : slope x y ≠ slope z t) : det (y - x) (t - z) ≠ 0 := by
  rw [ne_eq, ← code_eq_iff_det (sub_ne_zero.mpr (ne_of_apply_ne _ hxy.ne'))
    (sub_ne_zero.mpr (ne_of_apply_ne _ hzt.ne'))]
  exact fun h => he (congrArg chart h)

theorem Chain.slopes (hs : Chain S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x.re < y.re) (hyz : y.re < z.re) :
    slope x y < slope x z ∧ slope x z < slope y z := by
  have ht := hs.bends x hx y hy z hz hxy hyz
  simp only [turn, det, sub_re, sub_im] at ht
  rw [slope_eq hxy, slope_eq (hxy.trans hyz), slope_eq hyz,
    div_lt_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr (hxy.trans hyz)),
    div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hyz)) (sub_pos.mpr hyz)]
  constructor <;> linarith

theorem Chain.separate (hs : Chain S) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (ht : t ∈ S)
    (hxy : x.re < y.re) (hyz : y.re < z.re) (hzt : z.re < t.re) :
    slope x y < slope z t := by
  obtain ⟨h1, h2⟩ := hs.slopes hx hy hz hxy hyz
  obtain ⟨h3, h4⟩ := hs.slopes hy hz ht hyz hzt
  exact ((h1.trans h2).trans h3).trans h4

structure Run (S : Finset ℂ) (k : ℕ) where
  chain : Chain S
  x : ℕ → ℂ
  mem : ∀ i < 7 * k, x i ∈ S
  lt : ∀ i j : ℕ, i < j → j < 7 * k → (x i).re < (x j).re

theorem Chain.run (hs : Chain S) (hn : 7 * k ≤ S.card) : Nonempty (Run S k) := by
  let X := S.image Complex.re
  have hc : X.card = S.card := card_image_of_injOn hs.inj
  have hr : X.image (Grid.rank X) = range X.card := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ hx => mem_range.mpr (Grid.rank_lt hx)
    · rw [card_range, card_image_of_injOn (Grid.rank_inj X)]
  have hex : ∀ i < 7 * k, ∃ z ∈ S, Grid.rank X z.re = i := by
    intro i hi
    have hm : i ∈ X.image (Grid.rank X) := by rw [hr, mem_range]; omega
    obtain ⟨a, ha, he⟩ := mem_image.mp hm
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    exact ⟨z, hz, he⟩
  choose! f hf he using hex
  refine ⟨hs, f, hf, ?_⟩
  intro i j hij hj
  by_contra! h
  have := Grid.rank_mono X h
  rw [he j hj, he i (hij.trans hj)] at this
  omega

namespace Run
variable (r : Run S k) {i j : ℕ} {p : ℂ}

def a (i : ℕ) := r.x (3 * i)
def b (i : ℕ) := r.x (3 * i + 1)
def c (i : ℕ) := r.x (3 * i + 2)

def observers := (range k).image (fun i => r.x (6 * k + i))

theorem observers_card : r.observers.card = k := by
  rw [observers, card_image_of_injOn, card_range]
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have he' : (r.x (6 * k + i)).re = (r.x (6 * k + j)).re := congrArg Complex.re he
  rcases lt_trichotomy i j with h | h | h
  · exact ((r.lt _ _ (show 6 * k + i < 6 * k + j by omega) (by omega)).ne he').elim
  · exact h
  · exact ((r.lt _ _ (show 6 * k + j < 6 * k + i by omega) (by omega)).ne he'.symm).elim

theorem obs_mem (hp : p ∈ r.observers) : p ∈ S := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
  have := mem_range.mp hj
  exact r.mem _ (by omega)

theorem ha (hi : i < 2 * k) : r.a i ∈ S := r.mem _ (by omega)
theorem hb (hi : i < 2 * k) : r.b i ∈ S := r.mem _ (by omega)
theorem hc (hi : i < 2 * k) : r.c i ∈ S := r.mem _ (by omega)

theorem ab (hi : i < 2 * k) : (r.a i).re < (r.b i).re := r.lt _ _ (by omega) (by omega)
theorem bc (hi : i < 2 * k) : (r.b i).re < (r.c i).re := r.lt _ _ (by omega) (by omega)

theorem ca (hij : i < j) (hj : j < 2 * k) : (r.c i).re < (r.a j).re :=
  r.lt _ _ (by omega) (by omega)

theorem cp (hi : i < 2 * k) (hp : p ∈ r.observers) : (r.c i).re < p.re := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
  have := mem_range.mp hj
  exact r.lt _ _ (by omega) (by omega)

theorem bp (hi : i < 2 * k) (hp : p ∈ r.observers) : (r.b i).re < p.re :=
  (r.bc hi).trans (r.cp hi hp)

theorem ap (hi : i < 2 * k) (hp : p ∈ r.observers) : (r.a i).re < p.re :=
  (r.ab hi).trans (r.bp hi hp)

theorem side_lt (hij : i < j) (hj : j < 2 * k) :
    slope (r.a i) (r.b i) < slope (r.a j) (r.b j) := by
  have hi := hij.trans hj
  exact r.chain.separate (r.ha hi) (r.hb hi) (r.ha hj) (r.hb hj) (r.ab hi)
    ((r.bc hi).trans (r.ca hij hj)) (r.ab hj)

theorem sides (hi : i < 2 * k) (hj : j < 2 * k) (hne : i ≠ j) :
    det (r.b i - r.a i) (r.b j - r.a j) ≠ 0 := by
  apply det_ne_of_slope_ne (r.ab hi) (r.ab hj)
  exact (lt_or_gt_of_ne hne).elim (fun h => (r.side_lt h hj).ne)
    (fun h => (r.side_lt h hi).ne')

end Run
end Directions
