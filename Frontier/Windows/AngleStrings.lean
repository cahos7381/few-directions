/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleTransfer

/-!
# Short steps on long lines
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {Q : Finset ℂ} {d : ℂ}

def ray (Q : Finset ℂ) (x d : ℂ) :=
  Q.filter fun z => x ≠ z ∧ code (z-x) = d

def between (x y : ℂ) (z : ℂ) :=
  (x.re < z.re ∧ z.re ≤ y.re) ∨ (y.re ≤ z.re ∧ z.re < x.re)

/-- Only a bounded number of successive points in either direction are needed. -/
def neighborsOn (Q : Finset ℂ) (J : ℕ) (x d : ℂ) :=
  (ray Q x d).filter fun y => ((ray Q x d).filter (between x y)).card ≤ J

theorem neighbors_size (hc : Rank.Projection.Clean P) (hx : x ∈ P)
    (d : ℂ) (L : ℕ) : (neighborsOn P L x d).card ≤ 2*L := by
  let V := neighborsOn P L x d
  let A := V.filter fun y => x.re < y.re
  let W := V.filter fun y => y.re < x.re
  have hh (y) (hy : y ∈ V) := (mem_filter.mp hy).1
  have hs : V ⊆ A ∪ W := by
    intro y hy
    have hm := mem_filter.mp (hh y hy)
    rcases lt_or_gt_of_ne (hc.re_ne hx hm.1 hm.2.1) with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,ht⟩)
  have h₁ : A.card ≤ L := by
    rcases A.eq_empty_or_nonempty with he|he
    · rw [he,card_empty];exact Nat.zero_le _
    obtain ⟨y,hy,hm⟩ := exists_max_image A Complex.re he
    apply le_trans _ (mem_filter.mp (mem_filter.mp hy).1).2
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨hh z (mem_filter.mp hz).1,Or.inl ⟨(mem_filter.mp hz).2,hm z hz⟩⟩
  have h₂ : W.card ≤ L := by
    rcases W.eq_empty_or_nonempty with he|he
    · rw [he,card_empty];exact Nat.zero_le _
    obtain ⟨y,hy,hm⟩ := exists_min_image W Complex.re he
    apply le_trans _ (mem_filter.mp (mem_filter.mp hy).1).2
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨hh z (mem_filter.mp hz).1,Or.inr ⟨hm z hz,(mem_filter.mp hz).2⟩⟩
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))

def lineTest (K L : ℕ) : Test := fun Q =>
  Q.offDiag.filter fun e => K ≤ (ray Q e.1 (code (e.2-e.1))).card ∧
    e.2 ∈ neighborsOn Q L e.1 (code (e.2-e.1))

def paths (P : Finset ℂ) (K L : ℕ) :=
  ((lineTest K L P) ×ˢ P).filter fun w => w.2 ∈ ray P w.1.1 (code (w.1.2-w.1.1))

theorem paths_many (P : Finset ℂ) (K L : ℕ) :
    K*(lineTest K L P).card ≤ (paths P K L).card := by
  calc
    _ = ∑ _ ∈ lineTest K L P, K := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ f ∈ lineTest K L P, (ray P f.1 (code (f.2-f.1))).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2.1
    _ = _ := by
      unfold paths
      rw [card_filter,sum_product]
      apply sum_congr rfl
      intro f _
      rw [←card_filter]
      dsimp only
      rw [filter_mem_eq_inter,ray,inter_eq_right.mpr (filter_subset ..)]

theorem paths_few (hc : Rank.Projection.Clean P) (K L : ℕ) :
    (paths P K L).card ≤ 2*L*(Rich.richPairs P K).card := by
  let send := fun w : (ℂ × ℂ) × ℂ => (w.1.1,w.2)
  apply card_le_mul_card_image_of_maps_to (f:=send)
  · rintro ⟨⟨x,y⟩,z⟩ h
    obtain ⟨h,hz⟩ := mem_filter.mp h
    obtain ⟨he,hb⟩ := mem_product.mp h
    obtain ⟨hp,hk,_⟩ := mem_filter.mp he
    obtain ⟨hx,_,_⟩ := mem_offDiag.mp hp
    obtain ⟨_,hne,hd⟩ := mem_filter.mp hz
    dsimp only at hne hd hk
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hb,hne⟩,?_⟩
    apply hk.trans
    apply le_trans _ (Rich.mate_count P hne)
    apply card_le_card
    intro t ht
    obtain ⟨ht,_,he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,he.trans hd.symm⟩
  rintro ⟨x,z⟩ he
  apply le_trans _ (neighbors_size hc (mem_offDiag.mp (mem_filter.mp he).1).1 (code (z-x)) L)
  apply card_le_card_of_injOn (fun w : (ℂ × ℂ) × ℂ => w.1.2)
  · rintro ⟨⟨u,y⟩,p⟩ h
    obtain ⟨hh,hq⟩ := mem_filter.mp h
    dsimp only [send] at hq
    obtain ⟨hu,hz⟩ := Prod.mk.inj hq
    subst u p
    obtain ⟨h',hp⟩ := mem_filter.mp hh
    have hd := (mem_filter.mp hp).2.2
    dsimp only at hd ⊢
    rw [hd]
    exact (mem_filter.mp (mem_product.mp h').1).2.2
  intro a ha b hb h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  exact Prod.ext (Prod.ext h₁ h) h₂

end Directions.BandGap.Lift.Angles
