module

public import Addenda.Configurations.StepPalette

/-!
# The best competing centre attains the upper bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B X T : Finset ℂ} {p q x y u v z c t : ℂ} {n D h m k : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem choose_sector (ho : Odd h) (hs : n+2 ≤ h) (hd : h+4 < 2*n) :
    ∃ A, Sector A h ∧ A.card = n := by
  have hh : 0 < h := by omega
  have hn : 1 ∈ roots 3 := (mem_roots (by decide)).mpr (one_pow _)
  have h₀ := card_sdiff_add_card_inter (roots h) (roots 3)
  have h₁ := card_le_card (show roots h ∩ roots 3 ⊆ roots 3 from inter_subset_right)
  rw [card_roots hh] at h₀
  rw [card_roots (by decide : 0 < 3)] at h₁
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (show n-1 ≤ (roots h \ roots 3).card by omega)
  have h₂ : 1 ∉ B := fun e => (mem_sdiff.mp (hb e)).2 hn
  have h₃ : (insert 1 B).card = n := by rw [card_insert_of_notMem h₂];omega
  refine ⟨insert 1 B,⟨hh,ho,insert_subset ((mem_roots hh).mpr (one_pow h))
    (hb.trans sdiff_subset),mem_insert_self ..,?_,by omega⟩,h₃⟩
  intro x hx he
  rw [erase_insert h₂] at hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp (hb hx)
  have h₄ : (x^3)^2 = (1:ℂ)^2 := by rw [←pow_mul,one_pow];exact he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₄ with hu|hu
  · exact hn ((mem_roots (by decide)).mpr hu)
  have h₅ : (x^3)^h = 1 := by rw [pow_right_comm,(mem_roots hh).mp hx,one_pow]
  rw [hu,ho.neg_pow,one_pow] at h₅
  norm_num at h₅

theorem Sector.flat (a : Sector A h) :
    marked A k ∪ negs (reverseCap (marked A k)) ⊆ insert 0 (roots h) ∪ spoke k := by
  have hs : marked A k ⊆ insert 0 (roots h) ∪ spoke k :=
    union_subset_union (a.sub.trans (subset_insert ..)) (Subset.refl _)
  refine union_subset hs ?_
  intro x hx
  rw [mem_negs,reverse_mem,neg_neg] at hx
  rcases hx with rfl|hx
  · exact mem_union_left _ (mem_insert_self ..)
  exact hs hx.2

theorem post_in (a : Sector A h) (hi : n ≤ k) : post k n ∈ marked A k := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [post,site_one]
    exact a.one
  exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))

theorem site_reverse (a : Sector A h) (hi : n ≤ k) :
    -site k n ∈ reverseCap (marked A k) := by
  rw [reverse_mem,neg_neg]
  rcases n with _|n
  · exact .inl (by simp [site])
  exact .inr ⟨fun e => by have := site_inj k (e.trans (site_one k).symm);omega,
    post_in a (by omega : n ≤ k)⟩

theorem Sector.second (a : Sector A h) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      (marked A k ∩ (reverseCap (marked A k)).image (fun y => c+c-y)).card = k+1 ∧
      ∀ b : ℂ, b ≠ 0 →
        (marked A k ∩ (reverseCap (marked A k)).image (fun y => b+b-y)).card ≤ k+1 := by
  have hu (c : ℂ) (hc : c ≠ 0) := step_bound a.odd hc (a.flat (k := k))
  simp only [spoke_card] at hu
  let c := site k 1 / 2
  have hc : c ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    have h₀ : site k 0 = 0 := by simp [site]
    exact fun e => one_ne_zero (site_inj k (e.trans h₀.symm))
  refine ⟨c,hc,le_antisymm (hu c hc) ?_,hu⟩
  have hs : (range (k+1)).image (post k) ⊆
      marked A k ∩ (reverseCap (marked A k)).image (fun y => c+c-y) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hi : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    refine mem_inter.mpr ⟨post_in a hi,mem_image.mpr ⟨-site k j,site_reverse a hi,?_⟩⟩
    simp only [c,post,site,Nat.cast_add,Nat.cast_one]
    ring
  have ht := card_le_card hs
  rwa [card_image_of_injective _ (post_inj k),card_range] at ht


theorem crowd (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n) :
    7*10^29*((D+1)/2)^9*n^5 ≤ (n-(D-1))^7 := by
  have hc := roomy hd hn
  have hx : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hl : n ≤ 2*(n-(D-1)) := by omega
  have hD := Nat.pow_le_pow_left hd 19
  have hu := Nat.pow_le_pow_left (show (D+1)/2 ≤ D by omega) 9
  have he : 2^7*(7*10^29*((D+1)/2)^9) ≤ n^2 := by
    apply le_trans _ (Nat.pow_le_pow_left hn 2)
    have hb := Nat.mul_le_mul_right (D^9) hD
    have hl := Nat.zero_le (D^9)
    linarith only [hu,hb,hl]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^7 by decide)
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ he).trans
  rw [←pow_add,←mul_pow]
  exact Nat.pow_le_pow_left hl _

theorem choose_order (hk : 1 ≤ k) (hn : k^2+3*k+6 ≤ n) :
    ∃ h, Odd h ∧ (n-k)+2 ≤ h ∧ h+4 < 2*(n-k) ∧
      h+(n-k-1)*k + (if Even n then 1 else 0) = (k+1)*n := by
  have he : Even (k*(k+1)) := by
    rcases Nat.even_or_odd k with he|ho
    · exact he.mul_right _
    exact (ho.add_one).mul_left _
  have hp : 0 < k^2 := by positivity
  have h₀ : k*(k+1) = k^2+k := by ring
  have hj : n-k-1+1+k = n := by omega
  by_cases ho : Even n
  · rw [ite_eq_left ho]
    have hu : Odd (n-1) := by obtain ⟨w,hw⟩ := ho; exact ⟨w-1,by omega⟩
    refine ⟨n-1+k*(k+1),hu.add_even he,by omega,by omega,?_⟩
    linarith only [congrArg (· * k) hj,show n-1+1 = n by omega]
  rw [ite_eq_right ho]
  refine ⟨n+k*(k+1),(Nat.not_even_iff_odd.mp ho).add_even he,by omega,by omega,?_⟩
  linarith only [congrArg (· * k) hj]

end Duo

end Directions
