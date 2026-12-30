module

public import Addenda.Configurations.TightExtremal

/-!
# A lone excluded pair cannot save a direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Tight

open scoped Classical
open Gauge Parcel Atlas Spectrum
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {o p q r₁ r₂ : ι}
variable {f : ℂ → ℂ}

def isolated (A : Finset ι) (z : ι → ℂ) (i : ι) : Prop :=
  ∀ j∈A, z i=z j → i=j

def alone (S : Finset ι) (z : ι → ℂ) := S.filter (isolated S z)

theorem one_pair (h : Parcel.Clean S x y) (hi : i∈S) (hj : j∈S)
    (hne : i≠j) (hn : 5≤S.card) (he : covers S x y z E)
    (hf : ∀ k∈S, k≠i → k≠j → isolated S z k) : S.card ≤ E.card := by
  let d := Gauge.slope x y i j
  have hd : d∈dirs S x y := here hi hj (h.ne hi hj hne)
  have hr : ∀ k∈S, k≠i → k≠j → ∀ l∈S, x k ≠ x l → Gauge.slope x y k l∈E := by
    intro k hk hki hkj l hl hx
    exact he k hk l hl fun hg => hx (congrArg x (hf k hk hki hkj l hl hg))
  have hs : dirs S x y ⊆ insert d E := by
    intro a ha
    obtain ⟨k,hk,l,hl,hx,rfl⟩ := mem_dirs.mp ha
    by_cases h₁ : k≠i ∧ k≠j
    · exact mem_insert_of_mem (hr k hk h₁.1 h₁.2 l hl hx)
    by_cases h₂ : l≠i ∧ l≠j
    · rw [Parcel.symm]
      exact mem_insert_of_mem (hr l hl h₂.1 h₂.2 k hk hx.symm)
    simp only [not_and_or,not_not] at h₁ h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;>
      first | exact False.elim (hx rfl) | exact mem_insert_self .. |
        exact mem_insert.mpr (.inl (Parcel.symm ..))
  have hc := clean_count h (by omega)
  by_contra! hsmall
  have h₁ := card_le_card hs
  have h₂ := card_insert_le d E
  have hne' : d∉E := by
    intro hx
    rw [insert_eq_of_mem hx] at h₁
    omega
  let A := (S.erase i).erase j
  have hsub : A ⊆ S := (erase_subset ..).trans (erase_subset ..)
  have hk (k) (hk : k∈A) : ¬holds (lane S x y d k) x := by
    intro hg
    obtain ⟨l,hl,hn',hd'⟩ := partner (hsub hk) hg
    obtain ⟨hkj,hki⟩ := mem_erase.mp hk
    exact hne' (hd' ▸ hr k (hsub hk) (mem_erase.mp hki).1 hkj l hl hn')
  have hu := omissions h (by omega) (by omega) hd hsub hk
  unfold A at hu
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩),card_erase_of_mem hi] at hu
  omega

end Tight

end Directions
