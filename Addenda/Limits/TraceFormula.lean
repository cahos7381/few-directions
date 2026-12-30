module

public import Addenda.Limits.TraceDirection
public import Lift30.Background.Structure.StableBuild

/-!
# Six-point conics as an exact function of the axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound

def extra (A : Finset ℂ) (d : ℂ) :=
  ((powersetCard 4 A).filter (fun X => axis X ≠ 0 ∧ code (axis X) = d)).card

def axes (A : Finset ℂ) :=
  ((powersetCard 4 A).image axis).erase 0

theorem circle_complete (hs : A ⊆ O) (ha : 5 ≤ A.card)
    (hf : ∀ x ∈ O, x ∈ A ↔ ‖x‖ = 1) : Complete O A := by
  let q : Coeff := ![1,0,1,0,0,-1]
  have hu : Phase.UnitSet A := fun x hx => (hf _ (hs hx)).mp hx
  have ht (x) (hx : x ∈ A) : eval x q = 0 := by
    rw [show q = _ from rfl,power_eval,power,hu _ hx]
    norm_num
  have hq : q ≠ 0 := by intro h;have he := congrFun h 0;norm_num [q] at he
  refine ⟨hs,ha,hu.general,on_conic.mpr ⟨q,hq,ht⟩,?_⟩
  intro x hx he
  rw [hf _ hx]
  by_contra hn
  have hp : eval x q ≠ 0 := (power_eval x).symm ▸ power_ne hn
  have := limit hu.general ht (Subset.refl _) he hp
  omega

theorem Pair.full (p : Pair O A u v) (ha : 5 ≤ A.card)
    (he : O \ A = {u,v}) : Complete O A := by
  apply circle_complete p.sub ha
  intro x hx
  refine ⟨p.unit x,fun h => ?_⟩
  by_contra hn
  have ht := mem_sdiff.mpr ⟨hx,hn⟩
  rw [he,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact p.first h
  exact p.second h

theorem Pair.formula (p : Pair O A u (-u)) (ha : 7 ≤ A.card)
    (he : O \ A = {u,-u}) :
    count O 6 = (diameters A).card.choose 2 + extra A (code u) := by
  have hn : u ≠ 0 := fun h => p.diff (by simp [h])
  have hz : 0 ∉ A := fun h => unit_ne (p.unit _ h) rfl
  let B := (powersetCard 4 A).filter (fun X => axis X ≠ 0 ∧ code (axis X) = code u)
  have h : quadruples A u (-u) = balanced A ∪ B := by
    ext X
    simp only [B,quadruples,balanced,mem_union,mem_filter,mem_powersetCard]
    by_cases hx : X ⊆ A ∧ X.card = 4
    · have hu : Phase.UnitSet X := fun _ h => p.unit _ (hx.1 h)
      rw [p.direction (by omega) hx.1 hx.2,←axis_zero hu hx.2]
      by_cases ht : axis X = 0
      · simp [ht,det,hx]
      rw [←code_eq_iff_det ht hn]
      simp [ht,hx]
    tauto
  have hd : Disjoint (balanced A) B := by
    apply disjoint_left.mpr
    intro X hx hb
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    obtain ⟨hx,hc⟩ := mem_powersetCard.mp hx
    exact (mem_filter.mp hb).2.1 ((axis_zero (fun _ h => p.unit _ (hx h)) hc).mpr hs)
  rw [(p.full (by omega) he).six_eq p.gen ha he p.diff,h,card_union_of_disjoint hd,balanced_card hz]
  rfl


theorem figure_pair (ha : Phase.UnitSet A) (hg : General (figure A u))
    (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) : Pair (figure A u) A u (-u) :=
  ⟨hg,(subset_insert ..).trans (subset_insert ..),ha,mem_insert_of_mem (mem_insert_self ..),
    mem_insert_self ..,fun h => hn (neg_eq_self.mp h.symm),ho,by rwa [norm_neg]⟩

theorem figure_out (ha : Phase.UnitSet A) (ho : ‖u‖ ≠ 1) :
    figure A u \ A = {u,-u} := by
  have hm : u ∉ A := fun h => ho (ha _ h)
  have hm' : -u ∉ A := fun h => ho (by rw [←norm_neg,ha _ h])
  ext x
  simp only [figure,mem_sdiff,mem_insert,mem_singleton]
  grind

theorem no_extra (A : Finset ℂ) (hf : Fresh (insert 0 (both A ∪ axes A)) u) :
    extra A (code u) = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro X hx ht
  have hm : axis X ∈ axes A := mem_erase.mpr ⟨ht.1,mem_image_of_mem _ hx⟩
  apply hf.2 0 (mem_insert_self ..)
  rw [fan,zero_sub,code_neg,←ht.2]
  have he := code_sub_mem (mem_insert_of_mem (mem_union_right (both A) hm))
    (mem_insert_self 0 _) ht.1
  rwa [sub_zero] at he

theorem minimal (hc : 7 ≤ A.card) (hu : Phase.UnitSet A)
    (hf : Fresh (insert 0 (both A ∪ axes A)) u) (ho : ‖u‖ ≠ 1) :
    General (figure A u) ∧ u ≠ 0 ∧ (figure A u).card = A.card + 2 ∧
    (lines (figure A u)).card = (lines A).card + (both A).card + 1 ∧
    count (figure A u) 6 = (diameters A).card.choose 2 := by
  have ht : Phase.UnitSet (both A) := by
    intro x hx
    rcases mem_both.mp hx with h|h
    · exact hu _ h
    rw [←norm_neg,hu _ h]
  have hs : insert 0 (both A) ⊆ insert 0 (both A ∪ axes A) :=
    insert_subset_insert _ subset_union_left
  have hr : Fresh (insert 0 (both A)) u :=
    ⟨fun h => hf.1 (hs h),fun _ hx h => hf.2 _ (hs hx) (codes_mono hs h)⟩
  have hz : 0 ∉ both A := fun h => unit_ne (ht _ h) rfl
  have hA : A ⊆ both A := subset_union_left
  have hg : General (figure A u) := (general_pair ht.general (both_symm _) hz hr).mono
    (insert_subset_insert _ (insert_subset_insert _ hA))
  obtain ⟨hn,h₁,h₂⟩ := pair_notMem (both_symm _) hr
  refine ⟨hg,hn,?_,?_,?_⟩
  · rw [figure,card_insert_of_notMem (fun h => h₂ (insert_subset_insert _ hA h)),
      card_insert_of_notMem (fun h => h₁ (hA h))]
  · rw [card_lines,card_lines,figure,add_pair_exact hz hr]
  rw [(figure_pair hu hg hn ho).formula hc (figure_out hu ho),no_extra A hf,add_zero]

end Trace

end Directions
