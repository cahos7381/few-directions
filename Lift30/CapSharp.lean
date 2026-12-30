/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpCenter

/-!
# Sharpness of the exception count for a fixed linear direction bound

Every exceptional point can be interior. The direction count is exact
and the polygonal trace is the unique largest conic subset.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {n D h k : ℕ}

theorem full (hh : 6 ≤ h) (he : Even h) (hk : 2*k+6 ≤ h) :
    ∃ P A, LineBound P 3 ∧ Marked P A (h+2*k+1) (2*k+1) ((k+1)*h+k^2) := by
  obtain ⟨P,hP⟩ := built hh he k
  have h₀ : 0 < h := by omega
  refine ⟨_,_,adjoin hP (Subset.refl P) rfl hP.sub (by rw [hP.size]) ?_ ?_
    (by omega : 3 ≤ h) (Subset.refl _) (fun _ hx => roots_unit h₀ hx) hP.disk⟩
  · rw [card_roots h₀]
    omega
  rw [card_roots h₀]
  omega

theorem trimmed (hh : 6 ≤ h) (he : Even h) (hk : 2*k+7 ≤ h) :
    ∃ P A, LineBound P 3 ∧ Marked P A (h+2*k) (2*k+1) ((k+1)*h+k^2) := by
  obtain ⟨P,hP⟩ := built hh he k
  have h₀ : 0 < h := by omega
  obtain ⟨t,ht⟩ := he
  have ht' : 0 < t := by omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (roots t).card < (roots h).card by rw [card_roots h₀,card_roots ht'];omega)
  have hr : roots t ⊆ (roots h).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨fun h => hx' (h ▸ hy),?_⟩
    rw [mem_roots ht'] at hy
    rw [mem_roots h₀,ht,pow_add,hy,one_mul]
  have h₁ := card_erase_add_one hx
  rw [card_roots h₀] at h₁
  have h₂ := card_erase_add_one (hP.sub hx)
  rw [hP.size] at h₂
  refine ⟨_,_,adjoin hP (erase_subset ..) (hP.erase hh hx) (erase_subset_erase x hP.sub)
    (by omega) (by omega) (by omega) (by omega : 3 ≤ t) hr
    (fun _ hy => roots_unit h₀ (mem_erase.mp hy).2) ?_⟩
  intro y hy hn
  obtain ⟨hn',hy⟩ := mem_erase.mp hy
  exact hP.disk _ hy (fun h => hn (mem_erase.mpr ⟨hn',h⟩))

theorem model (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) :
    ∃ P A m, LineBound P 3 ∧ Marked P A n (2*D-1) m ∧
      m + D^2 + D*(n%2) = D*n+1 ∧ m ≤ D*n := by
  let k := D-1
  have hk : D = k+1 := by unfold k; omega
  let h := n-2*k-n%2
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  have hh : 6 ≤ h := by unfold h;omega
  have hl : h+2*k+n%2 = n := by unfold h;omega
  have h₁ : 1 ≤ D^2 := Nat.one_le_pow _ _ (by omega)
  have heq : (k+1)*h+k^2 + D^2 + D*(n%2) = D*n+1 := by
    rw [hk]
    linear_combination (k+1)*hl
  suffices ∃ P A, LineBound P 3 ∧ Marked P A n (2*k+1) ((k+1)*h+k^2) by
    obtain ⟨P,A,hp,ha⟩ := this
    exact ⟨P,A,_,hp,by rwa [show 2*D-1 = 2*k+1 by omega],heq,by omega⟩
  by_cases ho : n%2 = 0
  · have := trimmed hh he (by omega : 2*k+7 ≤ h)
    rwa [show h+2*k=n by omega] at this
  have := full hh he (by omega : 2*k+6 ≤ h)
  rwa [show h+2*k+1=n by omega] at this

theorem sharp (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ LineBound P 3 ∧ (lines P).card ≤ D*n ∧
      (∃ A ⊆ P, OnConic A ∧ A.card+(2*D-1) = n) ∧
      ∀ A ⊆ P, OnConic A → A.card+(2*D-1) ≤ n := by
  obtain ⟨P,V,m,hp,ha,_,hm⟩ := model hd hn
  refine ⟨P,ha.size,hp,ha.dirs.trans_le hm,⟨V,ha.sub,circle ha.circular,ha.hull⟩,?_⟩
  intro A hs hc
  have hh := ha.hull
  by_contra! h
  have he := ha.maximal A hs (by omega) hc
  rw [he] at h
  omega

end Directions.BandGap.Lift.CapSharp
