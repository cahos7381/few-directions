/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Extreme.ExtremeRayInitial
public import Critical31.Geometry.CriticalRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Two affine maps preserving all sufficiently large members of a finite ordered
set must have the same slope when the maps come from opposite orientations. -/

namespace IndexedSpokes.InitialRule

variable {A : Finset ℝ} {r a s b x : ℝ}

theorem above (h : InitialRule A r a) (hx : 2 ≤ idx A x) : r < x := by
  by_contra! hh
  have hu : idx A x ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy z hz
    obtain ⟨hy,ly⟩ := mem_filter.mp hy
    obtain ⟨hz,lz⟩ := mem_filter.mp hz
    exact mul_left_cancel₀ (add_pos zero_lt_one h.pa).ne'
      ((h.small _ hy (ly.trans_le hh)).trans (h.small _ hz (lz.trans_le hh)).symm)
  omega

theorem second_map (h : InitialRule A r a) (k : InitialRule A s b)
    (hp : b*a = 1) (he : s = b*r) (ha : 1 < a) (hx : x ∈ A) (hl : r < x) :
    a*x-r ∈ A := by
  have hb : b < 1 := by
    have := mul_lt_mul_of_pos_left ha k.pa
    linarith
  have hs : s < r := by rw [he];exact mul_lt_of_lt_one_left h.pr hb
  have hf : (x-s)/b = a*x-r := by
    rw [div_eq_iff k.pa.ne',he]
    linear_combination -x * hp
  rw [← hf]
  exact k.step x hx (hs.trans hl)

theorem squeeze (h : InitialRule A r a) (k : InitialRule A s b)
    (hp : b*a = 1) (he : s = b*r) (ha : 1 < a)
    {i : ℕ} (hi : 2 ≤ i) (hu : i+1 < A.card) :
    let x := value A i
    (x-r)/a ∈ A ∧ a*x-r ∈ A ∧ (x-r)/a < a*x-r ∧ a*x-r < x := by
  let x := value A i
  have hx : x ∈ A := value_mem (by omega)
  have hr : r < x := h.above (by dsimp [x];rwa [value_idx (by omega)])
  let M := A.max' ⟨x,hx⟩
  have hM : M ∈ A := max'_mem _ _
  have hm : x < M :=
    (value_lt (show i < i+1 by omega) hu).trans_le (A.le_max' _ (value_mem hu))
  have hg : a*M-r ≤ M :=
    A.le_max' _ (h.second_map k hp he ha hM (hr.trans hm))
  refine ⟨h.step _ hx hr,h.second_map k hp he ha hx hr,?_,?_⟩
  · have h₁ := div_lt_self (sub_pos.mpr hr) ha
    have h₂ := lt_mul_of_one_lt_left (h.pr.trans hr) ha
    change (x-r)/a < a*x-r
    linarith
  change a*x-r < x
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hm)]

/-- For the third, fourth and fifth radii the two maps must move points down
exactly two and one ranks. Composing the second map with itself forces equality
with the first at two distinct inputs, impossible for their respective slopes. -/
theorem not_above (h : InitialRule A r a) (k : InitialRule A s b)
    (hp : b*a = 1) (he : s = b*r) (hc : 6 ≤ A.card) (ha : 1 < a) : False := by
  let H (x : ℝ) := (x-r)/a
  let G (x : ℝ) := a*x-r
  let x := value A 2
  let y := value A 3
  let z := value A 4
  have hx : x ∈ A := value_mem (by omega)
  have hy : y ∈ A := value_mem (by omega)
  have ix : idx A x = 2 := value_idx (by omega)
  have iy : idx A y = 3 := value_idx (by omega)
  have iz : idx A z = 4 := value_idx (by omega)
  have hxy : x < y := value_lt (by decide : 2 < 3) (by omega)
  have hyz : y < z := value_lt (by decide : 3 < 4) (by omega)
  have hf (u v : ℝ) (hv : u < v) : H u < H v :=
    div_lt_div_of_pos_right (sub_lt_sub_right hv _) h.pa
  have hh : H x ∈ A ∧ G x ∈ A ∧ H x < G x ∧ G x < x :=
    h.squeeze k hp he ha (i:=2) le_rfl (by omega)
  have hh' : H y ∈ A ∧ G y ∈ A ∧ H y < G y ∧ G y < y :=
    h.squeeze k hp he ha (i:=3) (by decide) (by omega)
  have hh'' : H z ∈ A ∧ G z ∈ A ∧ H z < G z ∧ G z < z :=
    h.squeeze k hp he ha (i:=4) (by decide) (by omega)
  have h₂ := idx_incr hh.1 hh.2.2.1
  have g₂ := idx_incr hh.2.1 hh.2.2.2
  have h₃ := idx_incr hh'.1 hh'.2.2.1
  have g₃ := idx_incr hh'.2.1 hh'.2.2.2
  have h₄ := idx_incr hh''.1 hh''.2.2.1
  have g₄ := idx_incr hh''.2.1 hh''.2.2.2
  have h₂₃ := idx_incr hh.1 (hf _ _ hxy)
  have h₃₄ := idx_incr hh'.1 (hf _ _ hyz)
  have gy : G y = x := idx_inj hh'.2.1 hx (by omega)
  have gz : G z = y := idx_inj hh''.2.1 hy (by omega)
  have fy : H y = G x := idx_inj hh'.1 hh.2.1 (by omega)
  have fz : H z = G y := idx_inj hh''.1 hh'.2.1 (by omega)
  have expand (u v : ℝ) (hv : u < v) : v-u < G v - G u := by
    dsimp [G]
    linarith [lt_mul_of_one_lt_left (sub_pos.mpr hv) ha]
  have shrink : H z - H y < z-y := by
    dsimp [H]
    rw [← sub_div,sub_sub_sub_cancel_right]
    exact div_lt_self (sub_pos.mpr hyz) ha
  rw [fy,fz] at shrink
  have h₁ := expand _ _ hyz
  rw [gz,gy] at h₁
  exact (lt_irrefl _ (h₁.trans ((expand _ _ hxy).trans shrink)))

theorem equal_height (h : InitialRule A r a) (k : InitialRule A s b)
    (hp : b*a = 1) (he : s = b*r) (hc : 6 ≤ A.card) : a = 1 := by
  refine le_antisymm (le_of_not_gt (h.not_above k hp he hc)) ?_
  have hh : a*b = 1 := (mul_comm _ _).trans hp
  have hf : r = a*s := by rw [he,← mul_assoc,hh,one_mul]
  by_contra! ha
  apply k.not_above h hh hf hc
  have := mul_lt_mul_of_pos_left ha k.pa
  linarith

end IndexedSpokes.InitialRule

end Directions.Critical
