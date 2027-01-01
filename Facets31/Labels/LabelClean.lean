/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelSweep

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)
variable {U : Finset (Grid d)} {α β ρ level : ℝ}

theorem bad_count {α : Type*} {β : Type*} (s : Finset α) (t : Finset β) (p : α → β → Prop) :
    (((s ×ˢ t).filter (fun w => ¬p w.1 w.2)).card:ℝ) =
    s.card*(t.card:ℝ) - ∑ n∈s, ((t.filter (p n)).card:ℝ) := by
  have hc : ((s ×ˢ t).filter (fun w => p w.1 w.2)).card =
      ∑ n∈s, (t.filter (p n)).card := by simp only [card_filter,sum_product]
  have hh := card_filter_add_card_filter_not (s:=s ×ˢ t) (fun w => p w.1 w.2)
  rw [hc,card_product] at hh
  rw [eq_sub_iff_add_eq,add_comm,←Nat.cast_sum]
  exact_mod_cast hh

theorem Frame.bad (hm : 0<m) (M : ℕ) (level : ℝ) :
    let U := box d (m*M)
    U.card*(A.card:ℝ) - ∑ n∈U, ((h.inputs U m level n).card:ℝ) ≤
      ((crosses (tests U A M) (before q v A m) (h.after m) level).card:ℝ) := by
  intro U
  unfold inputs
  rw [←bad_count]
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn Prod.fst
  rintro ⟨n,x⟩ hp
  obtain ⟨hnx,hb⟩ := mem_filter.mp hp
  obtain ⟨hn,hx⟩ := mem_product.mp hnx
  by_contra hh
  apply hb
  intro i
  ext z
  rw [tag,tag,mem_filter,mem_filter]
  apply and_congr_right
  intro hz
  have hle := (h.cost i n (corner m z)).1 x hx
  refine ⟨fun hl => hl.trans hle,fun hg => le_of_not_gt (fun hl => ?_)⟩
  have hw : ((n,x),i,part m z) ∈ tests U A M :=
    mem_product.mpr ⟨hnx,mem_product.mpr ⟨mem_univ _,part_mem hm hz⟩⟩
  exact hh ⟨_,mem_filter.mpr ⟨hw,hl,hg⟩,rfl⟩

theorem Frame.choose (hm : 0<m) (M : ℕ) (hr : 0<r) (hab : α<β) :
    let U := box d (m*M)
    ∃ level, (r:ℝ)*α<level ∧ level≤(r:ℝ)*β ∧
      U.card*(A.card:ℝ) - ∑ n∈U, ((h.inputs U m level n).card:ℝ) ≤
        U.card*((d:ℝ)+1)*M^d*e/(β-α) := by
  intro U
  obtain ⟨h₁,h₂⟩ := h.sweep_gain U m M
  have hr' : 0<(r:ℝ) := by positivity
  have hh := mul_lt_mul_of_pos_left hab hr'
  obtain ⟨level,hl,hu,he⟩ := threshold h₁ hh
  refine ⟨level,hl,hu,((h.bad hm M level).trans he).trans ?_⟩
  refine (div_le_div_of_nonneg_right h₂ (sub_nonneg.mpr hh.le)).trans_eq ?_
  rw [←mul_sub]
  field_simp


end Label

end ComplexGap

end Directions.Critical
