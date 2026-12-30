/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpSteps

/-!
# A deletion bound at the upper direction count

One lost direction pays for deleting one exceptional opposite pair.
There is no assumption on the multiplicities of lines in the extension.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {P Q C : Finset ℂ} {x : ℂ} {j k : ℕ}

namespace Extended

theorem extend (h : Extended C P k) (hf : Fresh (insert 0 P) x) :
    Extended C (insert (-x) (insert x P)) (k+1) := by
  obtain ⟨hn,hx,hx'⟩ := pair_notMem h.symm hf
  refine ⟨h.core,h.general,?_,?_,h.sub.trans ((subset_insert ..).trans (subset_insert ..)),?_⟩
  · intro z hz
    simp only [mem_insert] at hz ⊢
    rcases hz with rfl|rfl|hz
    · simp
    · exact Or.inl rfl
    exact Or.inr (Or.inr (h.symm _ hz))
  · simp [h.zero,hn.symm,Ne.symm (neg_ne_zero.mpr hn)]
  rw [card_insert_of_notMem hx',card_insert_of_notMem hx,h.card]
  omega

theorem thin (h : Extended C P k) :
    ∃ j ≤ k, ∃ T ⊆ P, Extended C T j ∧ General T ∧
      (lines T).card = ceiling C j ∧ k+(lines P).card ≤ j+ceiling C k := by
  induction k generalizing P with
  | zero =>
    have hP : C=P := eq_of_subset_of_card_le h.sub (by simp [h.card])
    subst P
    exact ⟨0,le_rfl,C,Subset.refl _,h,h.general,by simp [ceiling],by simp [ceiling]⟩
  | succ k ih =>
    obtain ⟨x,hx,hc⟩ := exists_mem_notMem_of_card_lt_card
      (show C.card < P.card by rw [h.card];omega)
    obtain ⟨Q,hq,hn,he,rfl⟩ := h.erase hx hc
    obtain ⟨j,hj,T,ht,hu,hg,hf,hd⟩ := ih hq
    obtain ⟨hm,hm'⟩ := step hq.symm hq.zero he hn
    by_cases hx' : Fresh (insert 0 Q) x
    · have hv := fresh_subset hx' (insert_subset_insert 0 ht)
      refine ⟨j+1,by omega,_,insert_subset_insert _ (insert_subset_insert _ ht),hu.extend hv,
        general_pair hg hu.symm hu.zero hv,?_,?_⟩
      · rw [pair_count hu.symm hu.zero hv,hf,hu.card,ceiling_step]
      rw [ceiling_step]
      have := hq.card
      omega
    refine ⟨j,by omega,T,ht.trans ((subset_insert ..).trans (subset_insert ..)),hu,hg,hf,?_⟩
    have hh := hm'.not.mpr hx'
    rw [ceiling_step]
    have := hq.card
    omega

theorem upper (h : Extended C P k) : (lines P).card ≤ ceiling C k := by
  obtain ⟨j,hj,_,_,_,_,_,he⟩ := h.thin
  omega

theorem rigid (h : Extended C P k) (he : ceiling C k ≤ (lines P).card) : General P := by
  obtain ⟨j,hj,T,ht,hu,hg,_,hm⟩ := h.thin
  have hj' : j=k := by omega
  have hh : T=P := eq_of_subset_of_card_le ht (by rw [h.card,hu.card,hj'])
  rwa [← hh]

theorem fresh_last (h : Extended C P (k+1)) (he : ceiling C (k+1) ≤ (lines P).card)
    (hx : x ∈ P) (hc : x ∉ C) :
    ∃ Q, Extended C Q k ∧ P = insert (-x) (insert x Q) ∧
      Fresh (insert 0 Q) x ∧ (lines Q).card = ceiling C k := by
  obtain ⟨Q,hq,hn,hz,rfl⟩ := h.erase hx hc
  obtain ⟨hl,hh⟩ := step hq.symm hq.zero hz hn
  rw [ceiling_step] at he
  have := hq.card
  have := hq.upper
  exact ⟨Q,hq,rfl,hh.mp (by omega),by omega⟩

end Extended
end Directions.BandGap.Lift.CapSharp
