/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFirst

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The bottom and second-bottom heights yield at most two exceptions in a final gap. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

theorem top_two (G : Finset ℝ) :
    (G.filter fun z => G.card ≤ idx G z + 2).card ≤ 2 := by
  apply le_trans _ (card_range 2).le
  apply card_le_card_of_injOn (revIdx G)
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have := idx_add hz
    exact mem_range.mpr (by omega)
  intro x hx y hy he
  have h₁ := (mem_filter.mp hx).1
  have h₂ := (mem_filter.mp hy).1
  have := idx_add h₁
  have := idx_add h₂
  exact idx_inj h₁ h₂ (by omega)

theorem high_rank (hx : x ∈ G) (h : G.card ≤ (G.filter (· ≤ x)).card + 1) :
    G.card ≤ idx G x + 2 := by
  have hh : G.filter (· ≤ x) = insert x (G.filter (· < x)) := by
    ext z
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hz,he⟩
      exact he.eq_or_lt.imp id (fun hl => ⟨hz,hl⟩)
    rintro (rfl|⟨hz,hz'⟩)
    · exact ⟨hx,le_rfl⟩
    exact ⟨hz,hz'.le⟩
  rw [hh,card_insert_of_notMem (by simp)] at h
  unfold idx
  omega

theorem few_high (hA : ∀ x ∈ A, 0 < x) (hU : ∀ u ∈ U, 0 < u)
    (hu : u ∈ U) (hr : idx U u ≤ 1)
    (hh : ∀ x ∈ A, ∀ v ∈ U, b-x/v ∈ D)
    (he : (gap D a b).card = U.card) :
    (A.filter (fun x => a < b-x/u)).card ≤ 2 := by
  let G := gap D a b
  let m := U.max' ⟨u,hu⟩
  have hm : m ∈ U := max'_mem _ _
  have h₀ := hU _ hm
  apply le_trans _ (top_two G)
  apply card_le_card_of_injOn (fun x : ℝ => b-x/m)
  · intro x hx
    obtain ⟨hx,hhx⟩ := mem_filter.mp hx
    have hp := hA _ hx
    have hhit (v : ℝ) (hv : v ∈ U) (hl : u ≤ v) : b-x/v ∈ G := by
      have he' : x/v ≤ x/u := (div_le_div_iff₀ (hU _ hv) (hU _ hu)).mpr
        (mul_le_mul_of_nonneg_left hl hp.le)
      exact mem_filter.mpr ⟨hh x hx v hv,hhx.trans_le (sub_le_sub_left he' _),
        sub_lt_self _ (div_pos hp (hU _ hv))⟩
    have hm' := hhit _ hm (le_max' _ _ hu)
    refine mem_filter.mpr ⟨hm',high_rank hm' ?_⟩
    let T := U.filter (fun v => ¬ v < u)
    have hn : U.card ≤ T.card + 1 := by
      have hc := card_filter_add_card_filter_not (s:=U) (· < u)
      unfold idx at hr
      unfold T
      omega
    rw [show G.card = U.card from he]
    apply hn.trans
    apply Nat.add_le_add_right
    apply card_le_card_of_injOn (fun v : ℝ => b-x/v)
    · intro v hv
      obtain ⟨hv,hl⟩ := mem_filter.mp hv
      have he' : x/m ≤ x/v := (div_le_div_iff₀ h₀ (hU _ hv)).mpr
        (mul_le_mul_of_nonneg_left (le_max' _ _ hv) hp.le)
      exact mem_filter.mpr ⟨hhit v hv (le_of_not_gt hl),sub_le_sub_left he' _⟩
    intro v hv w hw h
    simpa only [sub_right_inj,div_eq_mul_inv,mul_right_inj' hp.ne',inv_inj] using h
  intro x _ y _ h
  exact (div_left_inj₀ h₀.ne').mp (sub_right_inj.mp h)

theorem in_band (hu : 0 < u) (hh : ∀ x ∈ A, b-x/u ∈ D) (a : ℝ) :
    (A.filter (fun x => 0 ≤ b-x/u ∧ b-x/u ≤ a)).card ≤ (band D 0 a).card := by
  apply card_le_card_of_injOn (fun x => b-x/u)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh _ hx,he⟩
  intro x _ y _ h
  exact (div_left_inj₀ hu.ne').mp (sub_right_inj.mp h)

end Directions.Critical
