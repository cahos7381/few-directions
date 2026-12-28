module

public import Directions.Conic.SectorConic

/-!
Many turns are necessary if the rich conic family covers few pairs.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers
variable {P A B X : Finset ℂ} {i j r u D N : ℕ} {x y : ℂ}

def hit (P : Finset ℂ) (u i j : ℕ) :=
  (covered P u).filter fun z => i ≤ tick P z.1 z.2 ∧ tick P z.1 z.2 < j

def load (P : Finset ℂ) (u i j : ℕ) (x : ℂ) :=
  ((hit P u i j).filter fun z => z.1 = x).card

theorem loaded (hX : Full P X) (hx : x ∈ X) (hY : u ≤ (B ∩ X).card)
    (hc : ∀ y ∈ B, meeting P i j x y) : u ≤ load P u i j x := by
  have hu := hY.trans (card_le_card inter_subset_right)
  apply hY.trans
  apply card_le_card_of_injOn (fun y => (x,y))
  · intro y hy
    obtain ⟨hb,hy⟩ := mem_inter.mp hy
    have hh : (x,y) ∈ covered P u :=
      mem_biUnion.mpr ⟨X,in_family.mpr ⟨hX,hu⟩,mem_product.mpr ⟨hx,hy⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,(hc _ hb).2⟩,rfl⟩
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem no_rect (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (sa : still P A i (i+D*r)) (sb : still P B i (i+D*r))
    (hr : 0 < r) (hu : factor D * u ≤ 2*r)
    (hn : linearLimit 6 4 (budget D) < 6*r)
    (hl : ∀ x ∈ A, load P u i (i+D*r) x < u) :
    (∑ a ∈ A, (B.filter (meeting P i (i+D*r) a)).card) ≤
      (P.card+P.card)*(3*r-1) := by
  by_contra! hd
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_card ha)
    (card_le_card hb))) hd
  obtain ⟨U,hU,V,hV,hU',hV',hc,_,_⟩ :=
    meeting_rectangle hp ha hb (by omega) sa sb (by omega) hs
  obtain ⟨A',ha',hna⟩ := exists_subset_card_eq hU'
  obtain ⟨B',hb',hnb⟩ := exists_subset_card_eq hV'
  have sb' : still P B' i (i+D*r) := fun _ hx _ hy => sb _ (hV (hb' hx)) _ (hV (hb' hy))
  have ha₀ := ha'.trans (hU.trans ha)
  have hb₀ := hb'.trans (hV.trans hb)
  obtain ⟨Y,hY,hQ,_,⟨x,hx⟩,hsize⟩ :=
    rectangular_gain hp ha₀ hb₀ sb' hna hnb (fun _ hx _ hy => hc _ (ha' hx) _ (hb' hy)) hn
  obtain ⟨X,hX,hy⟩ := Observers.extend (hY.trans (union_subset ha₀ hb₀)) hQ
  have hpos : 0 < factor D := by
    by_contra! h
    have : factor D = 0 := by omega
    rw [this,zero_mul] at hsize
    omega
  have hY' : u ≤ (B' ∩ X).card :=
    (Nat.le_of_mul_le_mul_left (hu.trans hsize) hpos).trans
      (card_le_card (inter_subset_inter (Subset.refl _) hy))
  obtain ⟨hx',hxY⟩ := mem_inter.mp hx
  exact (hl x (hU (ha' hx'))).not_ge
    (loaded hX (hy hxY) hY' (fun _ hy' => hc _ (ha' hx') _ (hb' hy')))

theorem row_le (hp : Regular P) (hb : B ⊆ P) (hx : x ∈ P) :
    (B.filter (meeting P i j x)).card ≤ j-i := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (tick P x)
  · intro y hy
    exact mem_Ico.mpr (mem_filter.mp hy).2.2
  intro y hy z hz he
  obtain ⟨hyb,hy'⟩ := mem_filter.mp hy
  obtain ⟨hzb,hz'⟩ := mem_filter.mp hz
  exact hp.unique (show Edge P (tick P x z) x y from
    ⟨hx,hb hyb,ne_of_apply_ne _ hy'.1.ne,he⟩)
    ⟨hx,hb hzb,ne_of_apply_ne _ hz'.1.ne,rfl⟩

theorem clean_to_hit (hp : Regular P) (i : ℕ)
    (hr : 0 < r) (hu : factor D * u ≤ 2*r)
    (hn : linearLimit 6 4 (budget D) < 6*r)
    (hL : D*r ≤ N*u) :
    (clean P i (i+D*r)).card ≤
      (P.card+P.card)*(3*r-1) + N*(hit P u i (i+D*r)).card := by
  let U := teamR P i (i+D*r)
  let V := teamL P i (i+D*r)
  let f := load P u i (i+D*r)
  let A := U.filter fun x => f x < u
  let E (x : ℂ) := (V.filter (meeting P i (i+D*r) x)).card
  have hu₀ : U ⊆ P := filter_subset _ _
  have hv₀ : V ⊆ P := filter_subset _ _
  have hsub : A ⊆ U := filter_subset _ _
  have hsa : still P A i (i+D*r) :=
    fun _ hx _ hy => teamR_still hp _ _ _ (hsub hx) _ (hsub hy)
  have h₁ : (∑ a ∈ A, E a) ≤ (P.card+P.card)*(3*r-1) :=
    no_rect hp (hsub.trans hu₀) hv₀ hsa (teamL_still hp _ _) hr hu hn
      (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (∑ a ∈ U, f a) ≤ (hit P u i (i+D*r)).card := by
    unfold f load
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [clean_card]
  calc
    _ ≤ ∑ a ∈ U, ((if f a < u then E a else 0) + N*f a) := by
      apply sum_le_sum
      intro a ha
      change E a ≤ _
      split
      · exact Nat.le_add_right _ _
      next h =>
        rw [zero_add]
        have h₃ : E a ≤ D*r := by
          simpa only [Nat.add_sub_cancel_left] using
            row_le (i := i) (j := i+D*r) hp hv₀ (hu₀ ha)
        exact h₃.trans (hL.trans (Nat.mul_le_mul_left _ (le_of_not_gt h)))
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,← mul_sum]
      exact Nat.add_le_add h₁ (Nat.mul_le_mul_left N h₂)

theorem hit_sum (P : Finset ℂ) (u L B : ℕ) :
    (∑ b ∈ range B, (hit P u (b*L) ((b+1)*L)).card) ≤ (covered P u).card := by
  let t (a : ℂ × ℂ) := tick P a.1 a.2 / L
  calc
    _ ≤ ∑ b ∈ range B, ((covered P u).filter fun a => t a = b).card := by
      apply sum_le_sum
      intro b _
      apply card_le_card
      intro a ha
      obtain ⟨h,h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h,Nat.div_eq_of_lt_le h₁ h₂⟩
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

end Directions.Wiring.Sectors
