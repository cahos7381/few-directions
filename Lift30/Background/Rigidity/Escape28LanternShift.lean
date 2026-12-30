module

public import Lift30.Background.Rigidity.Escape28Horizon

/-!
# Choosing two common translations inside a dense graph

The points may be collinear and the graph need not be symmetric.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

variable {P A : Finset ℂ} {R : ℂ → ℂ → Prop} {x u z : ℂ} {D : ℕ}

def dissents (P : Finset ℂ) (R : ℂ → ℂ → Prop) (x : ℂ) :=
  P.filter fun y => ¬R x y

def waste (P : Finset ℂ) (R : ℂ → ℂ → Prop) :=
  ∑ x ∈ P, (dissents P R x).card

def core (P : Finset ℂ) (R : ℂ → ℂ → Prop) :=
  P.filter fun x => 8*(dissents P R x).card ≤ P.card

def common (P : Finset ℂ) (R : ℂ → ℂ → Prop) (x u z : ℂ) :=
  (core P R).filter fun y => R x y ∧ R u y ∧ R z y

theorem core_bound (hn : 0 < P.card) (h : 64*waste P R ≤ P.card^2) :
    8*(P \ core P R).card ≤ P.card := by
  have hh : (P \ core P R).card*P.card ≤ 8*waste P R := by
    rw [← smul_eq_mul,← sum_const]
    have hs (x) (hx : x ∈ P \ core P R) : P.card ≤ 8*(dissents P R x).card := by
      obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun ht => he (mem_filter.mpr ⟨hx,ht⟩))
    apply (sum_le_sum hs).trans
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [hh,h]

theorem common_bound (hn : 0 < P.card) (h : 64*waste P R ≤ P.card^2)
    (hx : x ∈ core P R) (hu : u ∈ core P R) (hz : z ∈ core P R) :
    P.card ≤ 2*(common P R x u z).card := by
  let E := (P \ core P R) ∪ (dissents P R x ∪ (dissents P R u ∪ dissents P R z))
  have he : 2*E.card ≤ P.card := by
    have ht : E.card ≤ (P \ core P R).card +
        ((dissents P R x).card+((dissents P R u).card+(dissents P R z).card)) :=
      (card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans
        (Nat.add_le_add_left (card_union_le ..) _)) _)
    linarith only [ht,core_bound hn h,(mem_filter.mp hx).2,(mem_filter.mp hu).2,
      (mem_filter.mp hz).2]
  have hs : P ⊆ E ∪ common P R x u z := by
    intro y hy
    by_cases hg : y ∈ core P R
    · by_cases h₁ : R x y
      · by_cases h₂ : R u y
        · by_cases h₃ : R z y
          · exact mem_union_right _ (mem_filter.mpr ⟨hg,h₁,h₂,h₃⟩)
          exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨hy,h₃⟩))))
        exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨hy,h₂⟩))))
      exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hy,h₁⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,hg⟩))
  linarith only [he,(card_le_card hs).trans (card_union_le ..)]

theorem translate (hn : 0 < P.card) (hd : (P-P).card ≤ D*P.card)
    (ha : A ⊆ P) (F : ℂ → Finset ℂ) (hs : ∀ x ∈ A, F x ⊆ P)
    (hr : ∀ x ∈ A, P.card ≤ 2*(F x).card) :
    ∃ a : ℂ, ∃ U ⊆ A, A.card ≤ 2*D*U.card ∧ ∀ x ∈ U, x+a ∈ F x := by
  let X (a : ℂ) := A.filter fun x => x+a ∈ F x
  have hx (x) (h : x ∈ A) : (F x).card ≤ ((P-P).filter fun a => x+a ∈ F x).card := by
    apply card_le_card_of_injOn (fun y => y-x)
    · exact fun y hy => mem_filter.mpr ⟨mem_sub.mpr ⟨y,hs x h hy,x,ha h,rfl⟩,
        by simpa using hy⟩
    exact fun _ _ _ _ he => sub_left_inj.mp he
  have hh : A.card*P.card ≤ 2*∑ a ∈ P-P, (X a).card := by
    rw [← smul_eq_mul,← sum_const]
    have ht (x) (h : x ∈ A) := (hr x h).trans (Nat.mul_le_mul_left _ (hx x h))
    apply (sum_le_sum ht).trans_eq
    rw [← mul_sum]
    unfold X
    simp_rw [card_filter]
    rw [sum_comm]
  obtain ⟨v,hv⟩ := card_pos.mp hn
  obtain ⟨a,_,hm⟩ := (P-P).exists_max_image (fun a => (X a).card)
    ⟨v-v,mem_sub.mpr ⟨v,hv,v,hv,rfl⟩⟩
  refine ⟨a,X a,filter_subset ..,?_,fun x h => (mem_filter.mp h).2⟩
  have hy := sum_le_card_nsmul _ _ _ hm
  rw [smul_eq_mul] at hy
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [hh,hy,Nat.mul_le_mul_right (X a).card hd]

end Directions.BandGap.Escape28.Shift
