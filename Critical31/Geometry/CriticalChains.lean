/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalAxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Two downward-closed chains on the middle axis. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

structure Chains (A : Finset ℝ) : Prop where
  live : A.Nonempty
  small : ∀ x ∈ A, x ≤ 1 → x = 1 ∨ x = 1/2
  step : ∀ x ∈ A, 1 < x → x - 1 ∈ A

namespace Chains

theorem repr (h : Chains A) (hx : x ∈ A) : ∃ n : ℕ, x = n+1 ∨ x = n+1/2 := by
  induction x using WellFounded.induction (measure (idx A)).wf with
  | h x ih =>
    rcases le_or_gt x 1 with hl|hl
    · exact ⟨0,by simpa using h.small _ hx hl⟩
    have hh := h.step x hx hl
    obtain ⟨n,hn⟩ := ih (x-1) (idx_incr hh (sub_lt_self _ zero_lt_one)) hh
    refine ⟨n+1,?_⟩
    push_cast
    rcases hn with hn|hn
    · left;linarith
    right;linarith

theorem length (h : Chains A) (hc : 0 < c) :
    ∃ n : ℕ, ∀ i : ℕ, (i:ℝ)+c ∈ A ↔ i < n := by
  have he : ∃ n : ℕ, (n:ℝ)+c ∉ A := by
    obtain ⟨m,hm⟩ := exists_nat_gt (A.max' h.live)
    refine ⟨m,fun hh => ?_⟩
    exact (hm.trans (lt_add_of_pos_right _ hc)).not_ge (le_max' A _ hh)
  refine ⟨Nat.find he,fun i => ⟨fun hi => ?_,fun hi => of_not_not (Nat.find_min he hi)⟩⟩
  by_contra! hn
  apply Nat.find_spec he
  apply Nat.decreasingInduction' (motive:=fun k => (k:ℝ)+c ∈ A) _ hn hi
  intro k _ _ ih
  have hh := h.step _ ih (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k])
  rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+c-1 = k+c by ring] at hh
  exact hh

theorem explicit (h : Chains A) : ∃ m n : ℕ, A = halves m n := by
  obtain ⟨m,hm⟩ := h.length zero_lt_one
  obtain ⟨n,hn⟩ := h.length (by norm_num : (0:ℝ)<1/2)
  refine ⟨m,n,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,h|h⟩ := h.repr hx
    · rw [h] at hx
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr ((hm _).mp hx),h.symm⟩)
    rw [h] at hx
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr ((hn _).mp hx),h.symm⟩)
  intro hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hm _).mpr (mem_range.mp hi)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (hn _).mpr (mem_range.mp hi)

end Chains

namespace Chart

variable (C : Chart)

theorem first_step (hr : 1 < C.r) : C.b 1 = C.X 1 := by
  simpa using (C.all_rows hr _ hr).2.2

theorem first_chord (hr : 1 < C.r) (hx : x ∈ C.a) : C.X 1 - x ∈ C.D := by
  have hh := C.plus _ hr _ hx _ (C.hmem hr)
  rwa [C.first_step hr,(C.all_rows hr _ hr).2.1,div_one] at hh

theorem small_radius (hr : 1 < C.r) (hx : x ∈ C.a) (hl : x ≤ C.X 1) :
    x = C.X 1 ∨ x = C.X 1 / 2 := by
  rcases hl.eq_or_lt with he|he
  · exact Or.inl he
  right
  have hh := C.mix_only (i:=0) hr hr (C.early hr hr (by decide)) (C.first_chord hr hx)
    (by rw [C.base]; exact sub_pos.mpr he)
    (by norm_num; rw [C.first_step hr]; exact sub_lt_self _ (C.positive _ hx))
  norm_num [C.base,C.hbase hr,(C.all_rows hr _ hr).2.1,C.first_step hr,mix] at hh
  linarith

theorem scaled_chains (hr : 1 < C.r) : Chains (C.a.image (fun x => x/C.X 1)) := by
  have hp := C.xpos hr
  refine ⟨C.live.image _,?_,?_⟩
  · intro y hy hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [div_le_iff₀ hp,one_mul] at hl
    rcases C.small_radius hr hx hl with he|he
    · left;rw [he,div_self hp.ne']
    right
    rw [div_eq_iff hp.ne']
    linarith
  intro y hy hl
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [lt_div_iff₀ hp,one_mul] at hl
  have he := C.negative_mem hr (C.first_chord hr hx) (sub_neg.mpr hl)
  rw [neg_sub] at he
  exact mem_image.mpr ⟨_,he,by rw [sub_div,div_self hp.ne']⟩

end Chart

end Directions.Critical
