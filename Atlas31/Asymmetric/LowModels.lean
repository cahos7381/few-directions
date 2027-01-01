/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.TripodThree

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

/-- The three roots are selected by disjoint rational isolating intervals. -/
def g : ℝ := Classical.choose Tripod.first
def h : ℝ := Classical.choose Tripod.second
def k : ℝ := Classical.choose Tripod.third_ratio
def r : ℝ := Real.sqrt 2

theorem golden : 3/2 < g ∧ g < 2 ∧ Tripod.Valid g g :=
  Classical.choose_spec Tripod.first
theorem cubic : 7/5 < h ∧ h < 3/2 ∧ Tripod.Valid (h*h) h :=
  Classical.choose_spec Tripod.second
theorem last : 1 < k ∧ k < 7/5 ∧ Tripod.Valid (k+k) k :=
  Classical.choose_spec Tripod.third_ratio
theorem g_pos : 1 < g := golden.2.2.grow
theorem g_sq : g^2=g+1 := by rw [sq]; exact golden.2.2.law
theorem r_sq : r^2=2 := Real.sq_sqrt (by norm_num)
theorem r_pos : 1 < r := by
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  nlinarith [r_sq]

def arms (t : ℝ) (S : Finset ℂ) : Finset ℂ :=
  insert 0 (S ∪ S.image (fun x => (-t) • x))

def tri (t : ℝ) : Finset ℂ := {1,-I,(t-1) • I-1}

def thorn (t : ℝ) : Finset ℂ := {1,-I,I-t • (1:ℂ),(t+2) • (1:ℂ)}

def pent (a : ℝ) : Finset ℂ := {1,-I,a • I-1,a • (1-I),I-a • (1:ℂ)}

def triangle (t : ℝ) := arms t (tri t)
def spike (t : ℝ) := arms t (thorn t)
def pentagram (a : ℝ) := arms (a+1) (pent a)

end ShortAsym

open ShortAsym

/-- Representatives of the asymmetric affine classes, of orders 7, 7, 9, 11, 13, 13, 13. -/
def asymmetric : List (Finset ℂ) := [
  triangle 2,triangle g,spike r,pentagram g,
  Tripod.shape g g,Tripod.shape (h*h) h,Tripod.shape (k+k) k]

theorem asymmetric_length : asymmetric.length = 7 := rfl

def AsymmetricModels (P : Finset ℂ) : Prop :=
  ∃ Q ∈ asymmetric, ∃ F : PlaneMap, P.image F = Q

theorem AsymmetricModels.pull {P : Finset ℂ} (F : PlaneMap) (hm : AsymmetricModels (P.image F)) :
    AsymmetricModels P := by
  obtain ⟨Q,hQ,G,he⟩ := hm
  refine ⟨Q,hQ,F.trans G,?_⟩
  rw [image_image] at he
  exact he

theorem Tripod.Valid.anti {q t u v : ℝ} (hq : Tripod.Valid q t) (hu : Tripod.Valid u v)
    (ht : t < v) : u < q := by
  by_contra! h
  have he : (t-1)*q = 1 := by linarith [hq.law]
  have he' : (v-1)*u = 1 := by linarith [hu.law]
  have hh := mul_lt_mul_of_pos_right (sub_lt_sub_right ht 1) (zero_lt_one.trans hq.grow)
  have hh' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.scale.le)
  linarith

theorem Tripod.Valid.same {q t u v : ℝ} (hq : Tripod.Valid q t) (hu : Tripod.Valid u v)
    (hl : t < v → q ≤ u) (hr : v < t → u ≤ q) : t=v := by
  rcases lt_trichotomy t v with h|h|h
  · exact ((hq.anti hu h).not_ge (hl h)).elim
  · exact h
  exact ((hu.anti hq h).not_ge (hr h)).elim

theorem Tripod.Valid.listed {q t : ℝ} (hq : Tripod.Valid q t) :
    Tripod.shape q t ∈ asymmetric := by
  rcases hq.branch with he|he|he
  · rw [he] at hq
    have ht := hq.same golden.2.2 (fun h => h.le) (fun h => h.le)
    rw [he,ht]
    simp [asymmetric]
  · rw [he] at hq
    have ht := hq.same cubic.2.2 (fun hh =>
      mul_self_le_mul_self (zero_lt_one.trans hq.scale).le hh.le)
      (fun hh => mul_self_le_mul_self (zero_lt_one.trans cubic.2.2.scale).le hh.le)
    rw [he,ht]
    simp [asymmetric]
  rw [he] at hq
  have ht := hq.same last.2.2 (fun hh => add_le_add hh.le hh.le) (fun hh => add_le_add hh.le hh.le)
  rw [he,ht]
  simp [asymmetric]

theorem golden_eq {t : ℝ} (hp : 0 < t) (he : t^2=t+1) : t=g := by
  have hh : (t-g)*(t+g-1)=0 := by linear_combination he - g_sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by linarith [g_pos]))

theorem triangle_listed {t : ℝ} (ht : 1 < t) (he : t=2 ∨ t^2=t+1) :
    triangle t ∈ asymmetric := by
  rcases he with he|he
  · simp [asymmetric,he]
  rw [golden_eq (zero_lt_one.trans ht) he]
  simp [asymmetric]

theorem spike_listed {t : ℝ} (ht : 1 < t) (he : t^2=2) : spike t ∈ asymmetric := by
  have hh : (t-r)*(t+r)=0 := by linear_combination he - r_sq
  rw [sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by linarith [r_pos]))]
  simp [asymmetric]

theorem pentagram_listed {a : ℝ} (ha : 0 < a) (he : a^2=a+1) : pentagram a ∈ asymmetric := by
  rw [golden_eq ha he]
  simp [asymmetric]

end Directions.Critical
