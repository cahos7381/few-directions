module

public import Addenda.Asymptotics.Focus29Independent

/-!
# A long gap among the nearest ranks

For a unit in which at least one gap within H ranks has size at least
one, a bin of width strictly less than one contains at most 2(H+1)
such centers. No sparsity assumption on the other ranks is needed.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S U V : Finset ℝ} {μ d e a b : ℝ} {s : ℝ → ℝ}
    {H W C A L R M K i j : ℕ}


def Visible (S : Finset ℝ) (H : ℕ) (μ d : ℝ) : Prop :=
  ∃ i, Index S H d i ∧ 1 ≤ gap S μ i

theorem frame (h : Visible S H μ d) (hm : 0 < μ)
    (ha : a ∈ S) (hb : b ∈ S) (ht : μ*(b-a) < 1) :
    rank S d ≤ rank S a+H ∨ rank S b ≤ rank S d+H := by
  obtain ⟨i,⟨hi,h₁,h₂⟩,hh⟩ := h
  by_contra! hc
  have hl : a ≤ dir S i :=
    ordered ha (dir_spec (Nat.lt_of_succ_lt hi)).1 (by rw [(dir_spec (Nat.lt_of_succ_lt hi)).2]; omega)
  have hr : dir S (i+1) ≤ b :=
    ordered (dir_spec hi).1 hb (by rw [(dir_spec hi).2]; omega)
  exact ht.not_ge (hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub hr hl) hm.le))

theorem front (hm : 0 < μ) (hu : ∀ d ∈ U, d ∈ S ∧ Visible S H μ d)
    (hv : ∀ a ∈ U, ∀ b ∈ U, μ*(b-a) < 1) :
    U.card ≤ 2*(H+1) := by
  rcases U.eq_empty_or_nonempty with rfl|h
  · simp
  obtain ⟨a,ha,h₁⟩ := U.exists_min_image (rank S) h
  obtain ⟨b,hb,h₂⟩ := U.exists_max_image (rank S) h
  let X := Icc (rank S a) (rank S a+H)
  let Y := Icc (rank S b-H) (rank S b)
  have hi : U.image (rank S) ⊆ X ∪ Y := by
    apply image_subset_iff.mpr
    intro d hd
    have he := frame (hu d hd).2 hm (hu _ ha).1 (hu _ hb).1 (hv _ ha _ hb)
    rcases he with h'|h'
    · exact mem_union_left _ (mem_Icc.mpr ⟨h₁ _ hd,h'⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,h₂ _ hd⟩)
  have hs : U ⊆ S := fun d hd => (hu _ hd).1
  rw [← card_image_of_injOn ((rank_inj S).mono (coe_subset.mpr hs))]
  apply ((card_le_card hi).trans (card_union_le X Y)).trans
  unfold X Y
  rw [Nat.card_Icc,Nat.card_Icc]
  omega

theorem packing (hm : 0 < μ) (ha : a ∈ S) (hb : b ∈ S) (ht : μ*(b-a) ≤ R)
    (hu : ∀ x ∈ U, x ∈ S ∧ Visible S H μ x ∧ rank S a ≤ rank S x ∧ rank S x ≤ rank S b) :
    U.card ≤ 2*(H+1)*(R+1) := by
  let p (x : ℝ) := ⌊μ*(x-a)⌋₊
  have hp (x) (hx : x ∈ U) : (p x:ℝ) ≤ μ*(x-a) ∧ μ*(x-a) < (p x:ℝ)+1 := by
    obtain ⟨hs,_,h₁,_⟩ := hu x hx
    exact ⟨Nat.floor_le (mul_nonneg hm.le (sub_nonneg.mpr (ordered ha hs h₁))),
      Nat.lt_floor_add_one _⟩
  have hi : U.image p ⊆ range (R+1) := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hs,_,_,h₂⟩ := hu x hx
    have he : (p x:ℝ) ≤ R := (hp x hx).1.trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub (ordered hs hb h₂) (le_refl a)) hm.le).trans ht)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp he))
  have hb' : (U.image p).card ≤ R+1 := by simpa using card_le_card hi
  refine le_trans ?_ (Nat.mul_le_mul_left (2*(H+1)) hb')
  apply card_le_mul_card_image U
  intro i hi'
  apply front (S:=S) hm
  · intro x hx
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    exact ⟨(hu x hx).1,(hu x hx).2.1⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hh := hp y hy
  have hh' := hp x hx
  rw [hy'] at hh
  rw [hx'] at hh'
  linarith only [hh.2,hh'.1]

end Directions.BandGap.Escape28.Clock.Focus
