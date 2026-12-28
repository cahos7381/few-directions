module

public import Directions.NearMinimum.LinearModel
public import Directions.NearMinimum.LinearLocus
public import Directions.Occupancy.HullConcentrate
public import Directions.NearMinimum.MultiStatement

/-!
# Sharpness and uniqueness of the main conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {n D m k : ℕ} {P A : Finset ℂ}

theorem model (hd : 2 ≤ D) (hn : 4*D+1 ≤ n) :
    ∃ P A m, Exact P A n (2*(D-1)) m ∧ m+D^2 = D*n+1+D*(n%2) ∧ m ≤ D*n := by
  let k := D-1
  have hk : D = k+1 := by unfold k;omega
  let h := n-2*k+n%2
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  have hh : 6 ≤ h := by unfold h;omega
  have h₁ : D+1 ≤ D^2 := by nlinarith
  suffices ∃ P A, Exact P A n (2*k) ((k+1)*h+k^2) by
    obtain ⟨P,A,hP⟩ := this
    have heq : (k+1)*h+k^2+D^2 = D*n+1+D*(n%2) := by
      rw [hk]
      have hh' : h+2*k = n+n%2 := by unfold h;omega
      linear_combination (k+1)*hh'
    exact ⟨P,A,_,hP,heq,by
      have := Nat.mul_le_mul_left D (show n%2 ≤ 1 by omega)
      rw [mul_one] at this;omega⟩
  by_cases ho : n%2 = 0
  · have hl : 2*k+5 ≤ h := by unfold h;omega
    have hl' : h+2*k = n := by unfold h;omega
    have := even_model hh he hl
    rwa [hl'] at this
  have hl : 2*k+6 ≤ h := by unfold h;omega
  have hl' : h-1+2*k = n := by unfold h;omega
  have := odd_model hh he hl
  rwa [hl'] at this

theorem sufficient (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ n)
    (ht : 10^30*((D+1)/2)^9 ≤ n^2) (ha : n ≤ k+2*(D-1)) :
    7*10^29*((D+1)/2)^9*n^5 ≤ k^7 := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 1 ≤ 7)
  rw [pow_one] at h₁
  have h₂ := Nat.pow_le_pow_left (show 99*n ≤ 100*k by omega) 7
  rw [mul_pow,mul_pow] at h₂
  linarith only [h₂,Nat.mul_le_mul_right (n^5) ht,Nat.zero_le (n^7)]

open Corners

theorem dominant (hg : General P) (hs : A ⊆ P) (he : OnConic A)
    (ha : P.card ≤ A.card+2*(D-1)) :
    ∃ U ⊆ P, OnConic U ∧ A ⊆ U ∧
      ∀ B ⊆ P, OnConic B → 2*(D-1)+4 < B.card → B ⊆ U := by
  obtain ⟨q,hq,h⟩ := on_conic.mp he
  let U := locus P q
  have hu : A ⊆ U := fun _ hx => mem_filter.mpr ⟨hs hx,h _ hx⟩
  refine ⟨U,locus_subset ..,conic_locus hq,hu,?_⟩
  intro B hb he' hc x hx
  refine mem_filter.mpr ⟨hb hx,?_⟩
  by_contra hh
  obtain ⟨p,hp,hp'⟩ := on_conic.mp he'
  have ht : OnConic (insert x (B ∩ A)) := by
    apply on_conic.mpr
    refine ⟨p,hp,fun y hy => hp' y ?_⟩
    exact (insert_subset hx inter_subset_left) hy
  have hl := limit (hg.mono hs) h inter_subset_right ht hh
  have he₁ := card_le_card (sdiff_subset_sdiff hb (Subset.refl A))
  have he₂ := card_sdiff_add_card_inter B A
  have he₃ := card_sdiff_add_card_eq_card hs
  omega

end LinearBound

end Directions
