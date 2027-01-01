/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenCentre
public import Odd31.Even.EvenComplete
public import Atlas31.Assembly.SporadicList

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

theorem completion_iff_codes :
    Completion P a ↔ EvenCritical P ∧ a ∉ P ∧ codes (insert a P) = codes P := by
  refine ⟨fun h => ⟨h.even,h.1,h.codes_eq⟩,?_⟩
  rintro ⟨hp,ha,he⟩
  refine ⟨ha,?_,?_,?_⟩
  · exact fun hc => hp.noncol (hc.subset (show (P : Set ℂ) ⊆ (↑(insert a P) : Set ℂ)
      from fun _ hx => mem_insert_of_mem hx))
  · obtain ⟨k,hk⟩ := hp.even
    rw [card_insert_of_notMem ha]
    exact ⟨k,by omega⟩
  rw [card_lines,he,←card_lines,card_insert_of_notMem ha,Nat.add_sub_cancel]
  exact hp.count

theorem completion_iff_joins :
    Completion P a ↔ EvenCritical P ∧ a ∉ P ∧ ∀ x ∈ P, code (x-a) ∈ codes P := by
  rw [completion_iff_codes]
  refine and_congr_right fun _ => and_congr_right fun ha => ⟨?_,?_⟩
  · intro he x hx
    rw [←he]
    exact code_sub_mem (mem_insert_of_mem hx) (mem_insert_self _ _) (fun h => ha (h ▸ hx))
  intro hj
  apply Subset.antisymm _ (codes_mono (subset_insert a P))
  intro d hd
  obtain ⟨x,hx,y,hy,he,rfl⟩ := mem_codes.mp hd
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · exact (he rfl).elim
  · rw [code_sub_swap]
    exact hj _ hy'
  · exact hj _ hx'
  exact code_sub_mem hx' hy' he

/-- Central symmetry either on the whole set or after deleting one point. -/
def NearCentre (P : Finset ℂ) : Prop :=
  HasCentre P ∨ ∃ x ∈ P, HasCentre (P.erase x)

theorem core_completion (hp : EvenCritical P) (hx : x ∈ P)
    (hc : SymmetricAt (P.erase x) o) :
    Completion P (o+o-x) ∧ SymmetricAt (insert (o+o-x) P) o := by
  have ho : o ∈ P.erase x := by
    obtain ⟨k,hk⟩ := hp.even
    have he := card_erase_add_one hx
    exact hc.mem_of_odd ⟨k-1,by omega⟩
  have hn := (mem_erase.mp ho).1
  have ha : o+o-x ∉ P := by
    intro hh
    have he : o+o-x ≠ x := fun h => hn (mirror_fixed.mp h)
    have hh' := hc _ (mem_erase.mpr ⟨he,hh⟩)
    rw [sub_sub_cancel] at hh'
    exact notMem_erase _ _ hh'
  refine ⟨completion_iff_joins.mpr ⟨hp,ha,?_⟩,?_⟩
  · intro y hy
    by_cases he : y=x
    · subst y
      rw [show x-(o+o-x)=(2:ℝ) • (x-o) by rw [two_smul];abel,
        code_smul _ (by norm_num)]
      exact code_sub_mem hx (mem_erase.mp ho).2 hn.symm
    have hh := mem_erase.mp (hc _ (mem_erase.mpr ⟨he,hy⟩))
    rw [show y-(o+o-x) = x-(o+o-y) by abel]
    exact code_sub_mem hx hh.2 hh.1.symm
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · rw [sub_sub_cancel]
    exact mem_insert_of_mem hx
  by_cases he : y=x
  · subst y
    exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_erase.mp (hc _ (mem_erase.mpr ⟨he,hy⟩))).2

theorem near_of_mirror (ha : a ∉ P) (hc : SymmetricAt (insert a P) o) : NearCentre P := by
  by_cases he : o=a
  · subst o
    left
    exact ⟨a,show SymmetricAt P a by simpa only [erase_insert ha] using hc.erase⟩
  right
  have hn : o+o-a ≠ a := fun h => he (mirror_fixed.mp h)
  have hx := (mem_insert.mp (hc _ (mem_insert_self _ _))).resolve_left hn
  refine ⟨_,hx,o,?_⟩
  intro y hy
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  have hh := hc _ (mem_insert_of_mem hy)
  refine mem_erase.mpr ⟨fun he => ha ((sub_right_inj.mp he) ▸ hy),?_⟩
  exact (mem_insert.mp hh).resolve_left (fun he => hy' (by linear_combination -he))

theorem near_centre_iff (hp : EvenCritical P) :
    NearCentre P ↔ ∃ a, Completion P a ∧ HasCentre (insert a P) := by
  constructor
  · rintro (⟨o,ho⟩|⟨x,hx,o,ho⟩)
    · exact ⟨o,SymmetricAt.completion ho hp,o,SymmetricAt.insert ho⟩
    obtain ⟨ha,hs⟩ := core_completion hp hx ho
    exact ⟨_,ha,o,hs⟩
  rintro ⟨a,ha,o,ho⟩
  exact near_of_mirror ha.1 ho

theorem large_completable_iff (hp : EvenCritical P) (hn : 14 ≤ P.card) :
    (∃ a, Completion P a) ↔ NearCentre P := by
  rw [near_centre_iff hp]
  refine ⟨?_,fun ⟨a,ha,_⟩ => ⟨a,ha⟩⟩
  rintro ⟨a,ha⟩
  obtain ⟨o,_,ho⟩ := ha.2.central_symmetry (by rw [card_insert_of_notMem ha.1];omega)
  exact ⟨a,ha,o,ho⟩


end Directions.Critical
