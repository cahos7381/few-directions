module

public import Addenda.Configurations.PeriodRangeBinary

/-!
# Prescribed orders using exactly the requested number of marked residues
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

theorem short_seed (hd : 0<d) (hr : d≤2^r) : ∃ S,seed S d ∧ S.card≤r+1 := by
  induction r generalizing d with
  | zero =>
    rw [pow_zero] at hr
    rw [show d=1 by omega]
    exact ⟨_,seed_one,by simp⟩
  | succ r ih =>
    by_cases ha : d=1
    · subst d;exact ⟨_,seed_one,by simp⟩
    by_cases hb : d=2
    · subst d;exact ⟨_,seed_two,by simp⟩
    rw [pow_succ] at hr
    let h := (d+1)/2
    obtain ⟨S,hs,hc⟩ := ih (d:=h) (by omega) (by omega)
    exact ⟨_,hs.lift (h:=h) (d:=d) (by omega) (by omega) (by omega) (by omega),
      (card_insert_le ..).trans (by omega)⟩

theorem seed.add (hs : seed S d) (hc : S.card<d) :
    ∃ T,seed T d ∧ T.card=S.card+1 := by
  have hw : ∃ j,j<d ∧ j∉S := by
    by_contra! h
    have ht : range d⊆S := fun j hj => h j (mem_range.mp hj)
    have := card_le_card ht
    rw [card_range] at this
    omega
  let j := Nat.find hw
  obtain ⟨hj,hj'⟩ := Nat.find_spec hw
  change j<d at hj
  change j∉S at hj'
  have hp : 0<j := Nat.pos_of_ne_zero (by rintro h;exact hj' (h ▸ hs.2.1))
  have hk : j-1∈S := by
    by_contra he
    exact (Nat.sub_lt hp (by decide : 0<1)).not_ge (Nat.find_min' hw ⟨by omega,he⟩)
  have hu : S⊆insert j S := subset_insert ..
  refine ⟨insert j S,⟨insert_subset (mem_range.mpr hj) hs.1,hu hs.2.1,
    fun h => hu (hs.2.2.1 h),?_⟩,card_insert_of_notMem hj'⟩
  intro k hh h
  rw [Finset.insert_comm] at hh
  rcases mem_insert.mp hh with he|he
  · subst k
    exact ⟨j-1,hu hk,1,hu (hs.2.2.1 (by omega)),0,hu hs.2.1,by omega⟩
  exact (hs.2.2.2 k he h).more hu

theorem seed.pad (hs : seed S d) (hr : S.card≤r) (hl : r≤d) :
    ∃ T,seed T d ∧ T.card=r := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction q with
  | zero => exact ⟨_,hs,rfl⟩
  | succ q ih =>
    obtain ⟨T,ht,he⟩ := ih (by omega)
    obtain ⟨U,hu,hc⟩ := ht.add (by omega)
    exact ⟨_,hu,by omega⟩

theorem choose_seed (hd : 0<d) (hr : d≤2^r) (hl : r+1≤d) :
    ∃ S,seed S d ∧ S.card=r+1 := by
  obtain ⟨S,hs,hc⟩ := short_seed hd hr
  exact hs.pad hc hl

end PeriodRange

end Directions
