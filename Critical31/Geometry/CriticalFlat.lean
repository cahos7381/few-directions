/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalProgression

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The initial progression is horizontal for both short and long chains. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

theorem a_dir (hr : 1 < C.r) (hx : x ∈ C.a) : x ∈ C.D := by
  have hh := C.high _ C.some _ hx _ (C.hmem' C.some)
  simpa [C.base,C.first_opposite hr] using hh

theorem last_mem (hr : 1 < C.r) (hs : C.Thin C.last)
    (hx : x ∈ C.a) (hl : C.b C.last < x) : (x - C.b C.last) * C.h C.last ∈ C.a := by
  have hh : x - C.b C.last ∈ rightWing C.D (C.b C.last) :=
    mem_image.mpr ⟨x,mem_filter.mpr ⟨C.a_dir hr hx,hl⟩,rfl⟩
  obtain ⟨a,ha,u,hu,he⟩ := C.last_sat.repr hh
  rw [C.down_eq C.final (hs _ le_rfl) hu (C.hmem' C.final),C.opposite hr C.final hs,
      eq_div_iff (C.hpos C.final).ne'] at he
  exact he.symm ▸ ha

theorem last_reverse (hr : 1 < C.r) (hs : C.Thin C.last) :
    Almost C.a (2*C.last+1) (fun x => (x - C.b C.last) * C.h C.last) := by
  refine ⟨fun _ _ h => mul_lt_mul_of_pos_right (sub_lt_sub_right h _) (C.hpos C.final),?_⟩
  rw [←C.prefix_band C.final hs]
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨C.a_dir hr hx,(C.positive _ hx).le,le_of_not_gt
    (fun h => he (C.last_mem hr hs hx h))⟩

theorem short_flat (hr : 1 < C.r) (hs : C.last < 5) : C.l = 0 := by
  have ht := C.early hr C.final hs
  have h₁ := C.pull_up hr C.final ht
  have h₂ := C.last_reverse hr ht
  obtain ⟨x,_,he⟩ := commute_at C.large (h₁.relax (by omega)) (h₂.relax (by omega))
  have hi : 0 < C.last := by have := C.last_succ;omega
  have hh : C.h C.last = 1 := by
    have hp := C.hpos C.final
    apply mul_left_cancel₀ (C.bpos hi C.final).ne'
    unfold pull at he
    rw [mul_div_cancel_right₀ _ hp.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at he
    linarith
  rw [C.h_pattern hr C.final hs] at hh
  have hn : (C.last:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  apply mul_left_cancel₀ hn
  linarith

theorem flat (hr : 1 < C.r) : C.l = 0 := by
  by_cases hs : C.last < 5
  · exact C.short_flat hr hs
  have hn := C.last_succ
  apply height_constant (d:=C.X 1) C.large
  · intro i hi
    have h : i < C.r := by omega
    rw [←C.h_pattern hr h hi]
    exact C.hpos h
  intro i hi
  have h : i < C.r := by omega
  rw [←C.b_pattern hr h hi,←C.h_pattern hr h hi]
  exact C.pull_up hr h (C.early hr h hi)

def Row (i : ℕ) := C.d i = 1 ∧ C.h i = 1 ∧ C.b i = i * C.X 1

def Rows (n : ℕ) := ∀ i < n, C.Row i

theorem initial_row (hr : 1 < C.r) (hi : i < C.r) (hs : i < 5) : C.Row i := by
  refine ⟨C.early hr hi hs _ le_rfl,?_,?_⟩
  · rw [C.h_pattern hr hi hs,C.flat hr,mul_zero,add_zero]
  rw [C.b_pattern hr hi hs,C.flat hr,mul_zero,add_zero,div_one]

end Chart

end Directions.Critical
