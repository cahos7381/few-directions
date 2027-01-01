/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFlat

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The known angular grid and the last gap before a new ray. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

theorem rows_thin (h : C.Rows (j+1)) : C.Thin j :=
  fun _ hi => (h _ (by omega)).1

theorem grid (hr : 1 < C.r) (hj : j < C.r) (h : C.Rows (j+1))
    (hz : z ∈ C.D) (hl : 0 ≤ z) (hu : z ≤ C.b j) :
    ∃ n : ℕ, 2*z = n * C.X 1 := by
  induction j with
  | zero =>
    rw [C.base] at hu
    exact ⟨0,by simp [le_antisymm hu hl]⟩
  | succ j ih =>
    by_cases hh : z ≤ C.b j
    · exact ih (by omega) (fun i hi => h _ (by omega)) hh
    rcases hu.eq_or_lt with he|he
    · refine ⟨2*(j+1),?_⟩
      rw [he,(h (j+1) (by omega)).2.2]
      push_cast
      ring
    have hm := C.mix_only hr hj (C.rows_thin h) hz (lt_of_not_ge hh) he
    refine ⟨2*j+1,?_⟩
    rw [hm,(h j (by omega)).2.1,(h (j+1) (by omega)).2.1,
      (h j (by omega)).2.2,(h (j+1) (by omega)).2.2]
    unfold mix
    push_cast
    ring

def probe (j i : ℕ) (u : ℝ) := mix (C.b i) 1 (C.b j) u

theorem probe_formula (j i : ℕ) (u : ℝ) :
    C.probe j i u = (C.b j * u + C.b i)/(1 + u) := by
  unfold probe mix
  rw [mul_one,add_comm (C.b i)]

theorem probe_hit (hr : 1 < C.r) (hj : j < C.r) (h : C.Rows j)
    (hu : u ∈ C.U j) (hi : i < j) :
    C.probe j i u ∈ C.D ∧ 0 < C.probe j i u ∧ C.probe j i u < C.b j := by
  have hi' := hi.trans hj
  have hp := mix_lt (C.strict _ _ hi hj) zero_lt_one (C.hU _ hj _ hu)
  refine ⟨?_,(C.bnn hi').trans_lt hp.1,hp.2⟩
  have ht : C.Thin i := fun k hk => (h k (hk.trans_lt hi)).1
  have hm : (1:ℝ) ∈ C.V i := by
    have := C.hmem' hi'
    rw [C.opposite hr hi' ht,(h _ hi).2.1] at this
    exact this
  unfold probe
  rw [mix_swap]
  exact C.cross _ hj _ hi' _ hu _ hm

theorem probe_strict (hj : j < C.r) (hu : u ∈ C.U j) (hik : i < k) (hk : k < C.r) :
    C.probe j i u < C.probe j k u := by
  rw [C.probe_formula,C.probe_formula,div_lt_div_iff_of_pos_right (add_pos zero_lt_one
    (C.hU _ hj _ hu)),add_lt_add_iff_left]
  exact C.strict _ _ hik hk

theorem probe_lt (hj : j+1 < C.r) (hu : u ∈ C.U (j+1)) (hv : v ∈ C.U (j+1)) :
    C.probe (j+1) j u < C.probe (j+1) j v ↔ u < v := by
  have h₁ := C.hU _ hj _ hu
  have h₂ := C.hU _ hj _ hv
  have hh := C.strict _ _ (show j < j+1 by omega) hj
  rw [C.probe_formula,C.probe_formula,
    div_lt_div_iff₀ (add_pos zero_lt_one h₁) (add_pos zero_lt_one h₂)]
  have hp := sub_pos.mpr hh
  apply Iff.trans _ (mul_lt_mul_iff_right₀ hp)
  constructor <;> intro h <;> nlinarith

theorem probe_repr (hr : 1 < C.r) (hj : j+1 < C.r) (h : C.Rows (j+1))
    (hu : u ∈ C.U (j+1)) (hi : i < j) (hz : C.b j < C.probe (j+1) i u) :
    ∃ v ∈ C.U (j+1), v < u ∧ C.probe (j+1) i u = C.probe (j+1) j v := by
  have hh := C.probe_hit hr hj h hu (show i < j+1 by omega)
  obtain ⟨x,hx,v,hv,he⟩ := C.exact_split hj hh.1 hz hh.2.2
  have hj' : j < C.r := by omega
  rw [C.down_eq hj' (h j (by omega)).1 hx (C.hmem' hj'),
    C.opposite hr hj' (C.rows_thin h),(h j (by omega)).2.1] at he
  refine ⟨_,hv,(C.probe_lt hj hv hu).mp ?_,he⟩
  exact he.symm.trans_lt (C.probe_strict hj hu hi hj')

theorem probe_bound (hr : 1 < C.r) (hj : j+1 < C.r) (h : C.Rows (j+1))
    (hu : u ∈ C.U (j+1)) (hi : i < j) (hm : idx (C.U (j+1)) u ≤ 1)
    (hl : idx (C.U (j+1)) u = 0 ∨ i+1 < j) :
    C.probe (j+1) i u ≤ C.b j := by
  by_contra! hz
  obtain ⟨x,hx,hh,he⟩ := C.probe_repr hr hj h hu hi hz
  have h₁ := idx_incr hx hh
  rcases hl with hl|hl
  · omega
  have hg := C.probe_strict hj hu (show i < i+1 by omega) (hl.trans (by omega))
  obtain ⟨y,hy,hh',he'⟩ := C.probe_repr hr hj h hu hl (hz.trans hg)
  rw [he,he'] at hg
  have := idx_incr hx ((C.probe_lt hj hx hy).mp hg)
  have := idx_incr hy hh'
  omega

end Chart

end Directions.Critical
