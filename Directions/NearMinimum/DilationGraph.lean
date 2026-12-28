module

public import Directions.NearMinimum.DilationMoment

/-!
# A two-colour codegree estimate inside fibres of a product
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

section Graph
variable {ι τ κ : Type*}
    {D : Finset ι} {E : ι → Finset ι} {label : ι → τ} {key : ι → κ}

def forks (E : ι → Finset ι) (label : ι → τ) (x y z : ι) :=
  y ∈ E x ∧ z ∈ E x ∧ label y ≠ label z

theorem count_forks (hsub : ∀ x ∈ D, E x ⊆ D) (hl : ∀ x ∈ D, ∀ t, freq (E x) label t ≤ m)
    (x : ι) (hx : x ∈ D) :
    (E x).card^2 ≤ (E x).card*m +
      ∑ y ∈ D, ∑ z ∈ D, if forks E label x y z then 1 else 0 := by
  have he (y : ι) (hy : y ∈ E x) :
      (E x).card ≤ m + ∑ z ∈ D, if forks E label x y z then 1 else 0 := by
    rw [←card_as_sum]
    have hh : D.filter (forks E label x y) = (E x).filter fun z => ¬ label z = label y := by
      ext z
      simp only [mem_filter,forks,hy,true_and]
      exact ⟨fun h => ⟨h.2.1,Ne.symm h.2.2⟩,fun h => ⟨hsub x hx h.1,h.1,Ne.symm h.2⟩⟩
    rw [hh,←card_filter_add_card_filter_not (s:=E x) (fun z => label z=label y)]
    exact Nat.add_le_add_right (hl _ hx _) _
  have hm := sum_le_sum he
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at hm
  rw [sq]
  exact hm.trans (Nat.add_le_add_left (sum_le_sum_of_subset (hsub x hx)) _)

theorem graph_bound (hsub : ∀ x ∈ D, E x ⊆ D)
    (hl : ∀ x ∈ D, ∀ t, freq (E x) label t ≤ m)
    (hk : ∀ t, freq D key t ≤ K)
    (hc : ∀ x ∈ D, ∀ y ∈ E x, key x=key y)
    (hu : ∀ y ∈ D, ∀ z ∈ D, label y ≠ label z →
      (D.filter fun x => y ∈ E x ∧ z ∈ E x).card ≤ 2) :
    (∑ x ∈ D, (E x).card)^2 ≤
      D.card*((∑ x ∈ D, (E x).card)*m + D.card*(K*2)) := by
  have ht := sum_mul_sq_le_sq_mul_sq D (fun _ => 1) (fun x => (E x).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at ht
  apply ht.trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum (count_forks hsub hl))
  rw [sum_add_distrib,←sum_mul,sum_comm]
  apply Nat.add_le_add_left
  apply sum_le_card_nsmul
  intro y hy
  rw [sum_comm]
  have he (z) (hz : z ∈ D) : (∑ x ∈ D, if forks E label x y z then 1 else 0)
      ≤ if key z=key y then 2 else 0 := by
    rw [←card_as_sum]
    split_ifs with hh
    · by_cases h : label y = label z
      · simp [forks,h]
      exact le_trans (card_le_card fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩) (hu y hy z hz h)
    have ha : D.filter (fun x => forks E label x y z) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hy,hz,_⟩ := mem_filter.mp hx
      exact hh ((hc _ hx _ hz).symm.trans (hc _ hx _ hy))
    rw [ha,card_empty]
  apply le_trans (sum_le_sum he)
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hk _)

end Graph

end Dilations

end Directions
