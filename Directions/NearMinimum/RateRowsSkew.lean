module

public import Directions.NearMinimum.RateRowsRegular

/-!
# A half polygon with a single omitted diagonal
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

def clipped (s : ℕ) := insert s (range (s-1))

theorem clipped_card (hs : 1≤s) : (clipped s).card=s := by
  rw [clipped,card_insert_of_notMem (by simp),card_range,Nat.sub_add_cancel hs]

theorem clipped_indices (hs : 4≤s) (hh : h+1=2*s) (hi : i∈clipped s) : i<h := by
  simp only [clipped,mem_insert,mem_range] at hi
  omega

theorem clipped_zero (hs : 4≤s) (hh : h+1=2*s)
    (hi : i∈clipped s) (hj : j∈clipped s) (he : h∣i+j) : i=0 ∧ j=0 := by
  simp only [clipped,mem_insert,mem_range] at hi hj
  by_cases hz : i+j=0
  · omega
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) he
  have ht : h ∣ i+j-h := Nat.dvd_sub he (dvd_refl h)
  by_cases hq : i+j=h
  · omega
  have := Nat.le_of_dvd (show 0 < i+j-h by omega) ht
  omega

theorem clipped_pairs (hs : 4≤s) (hh : h+1=2*s) (hi : 0 < i) (hl : i<h) :
    ∃ a∈clipped s, ∃ b∈clipped s, a≠b ∧ a+b=i := by
  simp only [clipped,mem_insert,mem_range]
  by_cases hm : i<s-1
  · exact ⟨0,by omega,i,by omega,by omega,by omega⟩
  by_cases hn : i=s-1
  · exact ⟨1,by omega,s-2,by omega,by omega,by omega⟩
  exact ⟨s,by omega,i-s,by omega,by omega,by omega⟩

theorem clipped_example (hs : 4≤s) (hh : h+1=2*s) :
    ∃ Y⊆cyc h, Y.card=s ∧ 1∈Y ∧
      (∀ a∈Y, ∀ b∈Y, a*b=1 → a=1 ∧ b=1) ∧
      (cyc h).erase 1 ⊆ restricted Y := by
  have hp : 0<h := by omega
  obtain ⟨z,hz⟩ := cyc_gen hp
  let Y := (clipped s).image (z ^ ·)
  have h₀ : 1∈Y := mem_image.mpr ⟨0,by simp [clipped];omega,pow_zero _⟩
  refine ⟨Y,image_subset_iff.mpr (fun _ _ => cyc_index hp hz _),?_,h₀,?_,?_⟩
  · exact (card_image_of_injOn (fun _ hi _ hj =>
      hz.pow_inj (clipped_indices hs hh hi) (clipped_indices hs hh hj))).trans (clipped_card (by omega))
  · intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [←pow_add,hz.pow_eq_one_iff_dvd] at he
    obtain ⟨rfl,rfl⟩ := clipped_zero hs hh hi hj he
    simp
  intro x hx
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  rw [←all_indices hp hz] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,k,hk,hne,hk'⟩ := clipped_pairs hs hh (by
    by_contra! h
    exact hx' (by rw [show i=0 by omega,pow_zero])) (mem_range.mp hi)
  rw [←hk',pow_add]
  exact mul_mem_restricted (mem_image_of_mem _ hj) (mem_image_of_mem _ hk)
    (fun h => hne (hz.pow_inj (clipped_indices hs hh hj) (clipped_indices hs hh hk) h))

end CompleteViews.Rates

end Directions
