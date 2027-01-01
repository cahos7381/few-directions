/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Normalized growth of iterated sumsets by weighted deletion of one letter. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] {d h : ℕ} {b : Fin (d+1) → G}
    {X : Finset G} {f g : G → Word d}

theorem delete_one (hf : ∀ y∈X+piece b (h+1),Canonical b X (h+1) y (f y))
    (hg : ∀ x∈X+piece b h,Canonical b X h x (g x)) (i : Fin (d+1)) :
    ∑ y∈X+piece b (h+1),f y i ≤ ∑ x∈X+piece b h,(g x i+1) := by
  let Y := (X+piece b (h+1)).filter fun y => 0<f y i
  have hs : Y.image (·-b i) ⊆ X+piece b h := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    exact mem_piece_add.mpr ⟨_,(hf y hy).1.back hi⟩
  apply le_trans _ (sum_le_sum_of_subset hs (f:=fun x => g x i+1))
  rw [sum_image (show Set.InjOn (fun y => y-b i) ↑Y from sub_left_injective.injOn)]
  have ht : ∑ y∈Y, f y i = ∑ y∈X+piece b (h+1),f y i := by
    apply sum_subset (filter_subset ..)
    intro y hy hn
    exact Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hy,hp⟩))
  rw [←ht]
  apply le_of_eq
  apply sum_congr rfl
  intro y hy
  obtain ⟨hy',hi⟩ := mem_filter.mp hy
  have he := (hf y hy').delete hi (hg (y-b i) (hs (mem_image_of_mem _ hy)))
  rw [he]
  simp [unit]

theorem shadow (X : Finset G) (b : Fin (d+1) → G) (h : ℕ) :
    (h+1)*(X+piece b (h+1)).card ≤ (h+1+d)*(X+piece b h).card := by
  choose! f hf using fun y hy => canonical_exists
    (b:=b) (X:=X) (h:=h+1) (y:=y) hy
  choose! g hg using fun x hx => canonical_exists
    (b:=b) (X:=X) (h:=h) (y:=x) hx
  have hh : ∑ i, ∑ y∈X+piece b (h+1), f y i ≤
      ∑ i, ∑ x∈X+piece b h, (g x i+1) :=
    sum_le_sum (fun i _ => delete_one hf hg i)
  rw [sum_comm,sum_comm (s:=univ) (t:=X+piece b h)] at hh
  have he : ∀ y∈X+piece b (h+1), ∑ i,f y i=h+1 := fun y hy =>
    mem_words.mp (hf y hy).1.1
  have he' : ∀ x∈X+piece b h, ∑ i,(g x i+1)=h+1+d := by
    intro x hx
    rw [sum_add_distrib,mem_words.mp (hg x hx).1.1,sum_const,card_univ,Fintype.card_fin]
    simp [add_comm 1,add_assoc]
  rw [sum_congr rfl he,sum_congr rfl he',sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm,mul_comm _ (h+1+d)] at hh
  exact hh

theorem piece_card (b : Fin (d+1) → G) (h : ℕ) :
    (piece b h).card ≤ (h+d).choose d := by
  induction h with
  | zero => simp [piece_zero]
  | succ h ih =>
    have hs := shadow (0:Finset G) b h
    rw [zero_add,zero_add] at hs
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
    apply hs.trans
    apply (Nat.mul_le_mul_left _ ih).trans
    rw [mul_comm,add_right_comm h 1 d,Nat.choose_mul_succ_eq,mul_comm]
    have : h+d+1-d=h+1 := by omega
    rw [this]

end TaperD

end ComplexGap

end Directions.Critical
