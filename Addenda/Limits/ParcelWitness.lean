module

public import Addenda.Limits.ParcelPrimitive

/-!
# An explicit nonzero witness and the sharp asymptotic cross-direction bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}
open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ}

theorem witness (hh : holds S z) :
    ∃ p : ℂ[X], flat S z p ∧ p.natDegree < S.card ∧ p.coeff (S.card-1)≠0 := by
  obtain ⟨i,hi,j,hj,hne⟩ := hh
  have hn : i≠j := ne_of_apply_ne z hne
  let T := (S.erase i).erase j
  let q : ℂ[X] := ∏ k∈T, (X-C (z k))
  have he : T.card+1+1 = S.card := by
    rw [show T.card+1=(S.erase i).card from card_erase_add_one
      (mem_erase.mpr ⟨hn.symm,hj⟩),card_erase_add_one hi]
  obtain ⟨p,hp⟩ := primitive q
  have hq : q≠0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have ht : q.natDegree = T.card := by
    simp [q,natDegree_prod_of_monic,monic_X_sub_C]
  have h₀ : p.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h,derivative_C] at hp
    exact hq hp.symm
  have h₁ : p≠0 := fun h => h₀ (h ▸ natDegree_zero)
  have h₂ := natDegree_derivative p
  rw [hp,ht] at h₂
  refine ⟨p,?_,by omega,?_⟩
  · intro A ha a h
    apply dvd_trans (pow_dvd_pow _ (show A.card≤A.card-1+1 by omega))
    apply raise_power
    rw [hp]
    exact power_erase ha h hne
  rw [show S.card-1=p.natDegree by omega,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr h₁

theorem Approach.separate (h : Approach S w z F) (hh : holds S z) :
    ∃ p : ℂ[X], ∀ᶠ v in F, diff S (w v) (fun i => p.eval (z i)) ≠ 0 := by
  obtain ⟨p,hp,hd,hc⟩ := witness hh
  exact ⟨p,(h.leading hp hd).eventually_ne hc⟩

theorem Approach.across (h : Approach S w z F) (hh : holds S z) :
    ∀ᶠ v in F, ∀ y : ι → ℂ, Clean S (w v) y →
      ∀ E, covers S (w v) y z E → S.card ≤ E.card+1 := by
  obtain ⟨p,hp⟩ := h.separate hh
  filter_upwards [hp] with v hv
  intro y hc E he
  exact hc.cross (he.map (fun a => p.eval a)) hv

end Parcel

end Directions
