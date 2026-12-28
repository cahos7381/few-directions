module

public import Directions.NearMinimum.LinearSharp
public import Directions.NearMinimum.LinearPrincipal

/-!
# Adding the centre to an even polygon or to a one-point deletion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P A S : Finset ℂ} {h k n D : ℕ} {x : ℂ}

theorem Built.centre (g : Built P h k) (hs : S ⊆ P) (he : codes S = codes P) :
    codes (insert 0 S) = codes P := by
  have hz : 0 ∉ S := fun ht => g.nz (hs ht)
  rw [codes_insert hz,he,union_eq_left]
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have hx' : x ≠ 0 := fun h => hz (h ▸ hx)
  have h := code_sub_mem (g.symm x (hs hx)) (hs hx) (fun e => hx' (neg_eq_self.mp e))
  rw [Chord.pole_code hx'] at h
  rwa [fan,sub_zero]

theorem Built.add {t : ℕ} (g : Built P h k) (hs : S ⊆ P) (he : codes S = codes P)
    (ha : A ⊆ S) (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hd : ∀ x ∈ S, x ∉ A → ‖x‖ < 1/2)
    (ht : 3 ≤ t) (hr : roots t ⊆ A) (hn : S.card = n) (hc : A.card+2*k = n)
    (hl : 2*k+6 ≤ A.card) :
    Marked (insert 0 S) A (n+1) (2*k+1) ((k+1)*h+k^2) := by
  refine marked_of_polygon (ha.trans (subset_insert ..)) ?_ ?_ (by omega) (by omega) ht hr hu ?_
  · rw [card_insert_of_notMem (fun ht => g.nz (hs ht)),hn]
  · rw [card_lines,g.centre hs he,←card_lines,g.dirs]
  intro x hx hx'
  rcases mem_insert.mp hx with rfl|hx
  · norm_num
  exact hd _ hx hx'

theorem centred_even (hh : 6 ≤ h) (he : Even h) (hk : 2*k+6 ≤ h) :
    ∃ P A, Marked P A (h+2*k+1) (2*k+1) ((k+1)*h+k^2) := by
  obtain ⟨P,hP⟩ := built hh he k
  have h₀ : 0 < h := by omega
  exact ⟨_,_,hP.add (Subset.refl _) rfl hP.sub (fun _ hx => roots_unit h₀ hx)
    hP.disk (by omega : 3 ≤ h) (Subset.refl _) hP.size (by rw [card_roots h₀])
      (by rwa [card_roots h₀])⟩

theorem centred_odd (hh : 6 ≤ h) (he : Even h) (hk : 2*k+7 ≤ h) :
    ∃ P A, Marked P A (h-1+2*k+1) (2*k+1) ((k+1)*h+k^2) := by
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
  refine ⟨_,_,hP.add (erase_subset x P) (hP.erase hh hx) (erase_subset_erase x hP.sub)
    (fun _ hy => roots_unit h₀ (mem_erase.mp hy).2) ?_ (by omega : 3 ≤ t) hr
      (by omega) (by omega) (by omega)⟩
  intro y hy hn
  obtain ⟨hn',hy⟩ := mem_erase.mp hy
  exact hP.disk _ hy (fun h => hn (mem_erase.mpr ⟨hn',h⟩))


theorem centred (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) :
    ∃ P A m, Marked P A n (2*(D-1)+1) m ∧ m+D^2+D*(n%2) = D*n+1 ∧ m ≤ D*n := by
  let k := D-1
  have hk : D = k+1 := by unfold k;omega
  let h := n-1-2*k+(n-1)%2
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  have hh : 6 ≤ h := by unfold h;omega
  have h₁ : 1 ≤ D^2 := Nat.one_le_pow _ _ (by omega)
  suffices ∃ P A, Marked P A n (2*k+1) ((k+1)*h+k^2) by
    obtain ⟨P,A,hP⟩ := this
    have heq : (k+1)*h+k^2+D^2+D*(n%2) = D*n+1 := by
      rw [hk]
      have hh' : h+2*k+n%2 = n := by unfold h;omega
      linear_combination (k+1)*hh'
    exact ⟨P,A,_,hP,heq,by omega⟩
  by_cases ho : (n-1)%2 = 0
  · have hl : 2*k+6 ≤ h := by unfold h;omega
    have hl' : h+2*k+1 = n := by unfold h;omega
    have := centred_even hh he hl
    rwa [hl'] at this
  have hl : 2*k+7 ≤ h := by unfold h;omega
  have hl' : h-1+2*k+1 = n := by unfold h;omega
  have := centred_odd hh he hl
  rwa [hl'] at this

theorem enough (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ n)
    (ht : 10^30*((D+1)/2)^9 ≤ n^2) (ha : n ≤ k+2*(D-1)+1) :
    7*10^29*((D+1)/2)^9*n^5 ≤ k^7 := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 1 ≤ 7)
  rw [pow_one] at h₁
  have h₂ := Nat.pow_le_pow_left (show 99*n ≤ 100*k by omega) 7
  rw [mul_pow,mul_pow] at h₂
  linarith only [h₂,Nat.mul_le_mul_right (n^5) ht,Nat.zero_le (n^7)]

end LinearBound

end Directions
