/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexTriple
public import Critical31.Geometry.CriticalGeom

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- A finite list of successive powers. -/
structure PowerList (A : Finset ℝ) (q : ℝ) : Prop where
  grow : 1 < q
  mem : ∀ x : ℝ, x ∈ A ↔ ∃ n : ℕ, n < A.card ∧ x = q^n

namespace PowerList

variable {A : Finset ℝ} {q x y : ℝ} {n : ℕ} (P : PowerList A q)
include P

theorem pow_mem (h : n < A.card) : q^n ∈ A := (P.mem _).mpr ⟨n,h,rfl⟩

theorem base_mem (h : 1 < A.card) : q ∈ A := by
  simpa using P.pow_mem h

theorem repr (h : x ∈ A) : ∃ n : ℕ, n < A.card ∧ x = q^n := (P.mem x).mp h

theorem top (ha : A.Nonempty) : A.max' ha = q^(A.card-1) := by
  have hp := card_pos.mpr ha
  obtain ⟨n,hn,e⟩ := P.repr (max'_mem A ha)
  apply le_antisymm _ (le_max' _ _ (P.pow_mem (show A.card-1 < A.card by omega)))
  rw [e]
  exact pow_le_pow_right₀ P.grow.le (by omega)

theorem unique (h : 1 < A.card) {r : ℝ} (R : PowerList A r) : q = r := by
  obtain ⟨n,_,hn⟩ := P.repr (R.base_mem h)
  obtain ⟨m,_,hm⟩ := R.repr (P.base_mem h)
  have hn' : 1 ≤ n := by
    by_contra! hh
    rw [show n=0 by omega,pow_zero] at hn
    exact R.grow.ne' hn
  have hm' : 1 ≤ m := by
    by_contra! hh
    rw [show m=0 by omega,pow_zero] at hm
    exact P.grow.ne' hm
  have h₁ := pow_le_pow_right₀ P.grow.le hn'
  have h₂ := pow_le_pow_right₀ R.grow.le hm'
  rw [pow_one,←hn] at h₁
  rw [pow_one,←hm] at h₂
  exact le_antisymm h₁ h₂

end PowerList

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ} {q b : ℝ}

theorem geom_powers (h : Geometric (C.A i) q) : PowerList (C.A i) q := by
  have hi := C.one i
  have hz : idx (C.A i) 1 = 0 := by
    by_contra! h'
    obtain ⟨u,hu,hu'⟩ := (pos_idx _ _).mp (Nat.pos_of_ne_zero h')
    exact hu'.not_ge (C.least _ _ hu)
  have hq (n : ℕ) (hn : n < (C.A i).card) : value (C.A i) n = q^n := by
    have he := h.jump (i:=0) (n:=n) (by omega)
    rw [zero_add,← hz,idx_value hi,mul_one] at he
    exact he
  refine ⟨h.grow,fun x => ⟨fun hx => ?_,?_⟩⟩
  · exact ⟨idx _ x,idx_lt hx,(idx_value hx).symm.trans (hq _ (idx_lt hx))⟩
  · rintro ⟨n,hn,rfl⟩
    rw [←hq n hn]
    exact value_mem hn

theorem adjacent_powers (h : 1 < C.d i) (h' : 1 < C.d (i+1)) :
    ∃ q : ℝ, PowerList (C.A i) q ∧ PowerList (C.A (i+1)) q := by
  obtain ⟨V,hv⟩ := C.sat i
  obtain ⟨q,h₁,h₂,_⟩ := hv.geometric h h'
  exact ⟨q,C.geom_powers h₁,C.geom_powers h₂⟩

theorem common_powers (h : ∀ i : ℤ, 1 < C.d i) :
    ∃ q : ℝ, ∀ i : ℤ, PowerList (C.A i) q := by
  obtain ⟨q,hq,_⟩ := C.adjacent_powers (h 0) (h _)
  refine ⟨q,?_⟩
  intro i
  induction i using Int.induction_on with
  | zero => exact hq
  | succ i ih =>
    obtain ⟨r,h₁,h₂⟩ := C.adjacent_powers (h i) (h _)
    rw [ih.unique (h i) h₁]
    exact h₂
  | pred i ih =>
    obtain ⟨r,h₁,h₂⟩ := C.adjacent_powers (h (-(i:ℤ)-1)) (h _)
    rw [sub_add_cancel] at h₂
    rw [ih.unique (h _) h₂]
    exact h₁

theorem B_repr (h : PowerList (C.A i) q) (hb : b ∈ C.B i) :
    ∃ n : ℕ, n < C.d i ∧ b = (q^n)⁻¹ := by
  have hm : C.M i = q^((C.A i).card-1) := h.top _
  obtain ⟨m,hm',he⟩ := h.repr (C.mem_B.mp hb)
  rw [hm] at he
  let n := (C.A i).card-1-m
  have hn : n + m = (C.A i).card-1 := by unfold n; omega
  refine ⟨n,by unfold d n; omega,?_⟩
  have hp : 0 < q := zero_lt_one.trans h.grow
  rw [←hn,pow_add,←mul_assoc] at he
  rw [←one_div,eq_div_iff (pow_pos hp _).ne']
  exact mul_right_cancel₀ (pow_pos hp m).ne' (by rwa [one_mul])

theorem B_inv_pow (h : PowerList (C.A i) q) {n : ℕ} (hn : n < C.d i) :
    (q^n)⁻¹ ∈ C.B i := by
  have hm : C.M i = q^((C.A i).card-1) := h.top _
  let m := (C.A i).card-1-n
  unfold d at hn
  have he : n + m = (C.A i).card-1 := by unfold m; omega
  rw [C.mem_B,hm,←he,pow_add,inv_mul_cancel_left₀ (pow_pos (zero_lt_one.trans h.grow) n).ne']
  exact h.pow_mem (by unfold m; omega)

end IndexedSpokes

end Directions.Critical
