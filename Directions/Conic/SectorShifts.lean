module

public import Directions.Conic.SectorTeams

/-!
# Changes of side across successive crossing intervals
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

variable {α β : Type*} {A : Finset α} {B : Finset β} {r : ℕ}
variable {P U V : Finset ℂ} {x y z : ℂ} {i j : ℕ}

/-- A pair (x,y) is counted if the next incident edge of x is on the other side.
The last incident edge has no successor. -/
def turns (P : Finset ℂ) := P.offDiag.filter fun a =>
  ∃ z ∈ P, z ≠ a.1 ∧ tick P a.1 a.2 < tick P a.1 z ∧
    ((a.2.re < a.1.re ∧ a.1.re < z.re) ∨ (z.re < a.1.re ∧ a.1.re < a.2.re)) ∧
    ∀ w ∈ P, w ≠ a.1 → tick P a.1 a.2 < tick P a.1 w → tick P a.1 z ≤ tick P a.1 w

theorem mixed_turn (hp : Regular P) (hx : x ∈ mixed P i j) :
    ∃ y, (x,y) ∈ turns P ∧ i ≤ tick P x y ∧ tick P x y < j := by
  obtain ⟨hxp,hl,hr⟩ := mem_filter.mp hx
  have h₁ : ∃ y ∈ P, meeting P i j y x :=
    by_contra fun h => hl (mem_filter.mpr ⟨hxp,h⟩)
  have h₂ : ∃ y ∈ P, meeting P i j x y :=
    by_contra fun h => hr (mem_filter.mpr ⟨hxp,h⟩)
  let S := (P ×ˢ P).filter fun a => meeting P i j a.1 x ∧ meeting P i j x a.2
  have hs : S.Nonempty := by
    obtain ⟨u,hu,hu'⟩ := h₁
    obtain ⟨v,hv,hv'⟩ := h₂
    exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hu',hv'⟩⟩
  let F (u v : ℂ) := tick P x u - tick P x v + (tick P x v - tick P x u)
  obtain ⟨⟨u,v⟩,h,hmin⟩ := S.exists_min_image (fun a => F a.1 a.2) hs
  obtain ⟨h,hux,hxv⟩ := mem_filter.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp h
  change meeting P i j u x at hux
  change meeting P i j x v at hxv
  obtain ⟨hu',h₃,h₄⟩ := hux
  obtain ⟨hv',h₅,h₆⟩ := hxv
  rw [tick_symm] at h₃ h₄
  have hux' : x ≠ u := fun e => hu'.ne (congrArg Complex.re e.symm)
  have hxv' : x ≠ v := fun e => hv'.ne (congrArg Complex.re e)
  have hn : tick P x u ≠ tick P x v := by
    intro he
    have h' := hp.unique (show Edge P (tick P x v) x u from ⟨hxp,hu,hux',he⟩)
      (show Edge P (tick P x v) x v from ⟨hxp,hv,hxv',rfl⟩)
    exact (hu'.trans hv').ne (congrArg Complex.re h')
  have hgap : ∀ z ∈ P, z ≠ x → i ≤ tick P x z → tick P x z < j →
      min (tick P x u) (tick P x v) < tick P x z →
      tick P x z < max (tick P x u) (tick P x v) → False := by
    intro z hz hzx hi hj hlo hhi
    rcases lt_or_gt_of_ne (hp.re_ne hz hxp hzx) with h|h
    · have hm := hmin (z,v) (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hv⟩,
        ⟨h,by rw [tick_symm];exact hi,by rw [tick_symm];exact hj⟩,hv',h₅,h₆⟩)
      change F u v ≤ F z v at hm
      unfold F at hm
      omega
    have hm := hmin (u,z) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hz⟩,
      ⟨hu',by rw [tick_symm];exact h₃,by rw [tick_symm];exact h₄⟩,h,hi,hj⟩)
    change F u v ≤ F u z at hm
    unfold F at hm
    omega
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨u,mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxp,hu,hux'⟩,v,hv,hxv'.symm,h,
      Or.inl ⟨hu',hv'⟩,?_⟩,h₃,h₄⟩
    intro w hw hwx h'
    change tick P x u < tick P x w at h'
    change tick P x v ≤ tick P x w
    exact le_of_not_gt fun hh => hgap w hw hwx (by omega) (by omega) (by omega) (by omega)
  refine ⟨v,mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxp,hv,hxv'⟩,u,hu,hux'.symm,h,
    Or.inr ⟨hu',hv'⟩,?_⟩,h₅,h₆⟩
  intro w hw hwx h'
  change tick P x v < tick P x w at h'
  change tick P x u ≤ tick P x w
  exact le_of_not_gt fun hh => hgap w hw hwx (by omega) (by omega) (by omega) (by omega)

theorem mixed_sum (hp : Regular P) (L B : ℕ) :
    (∑ b ∈ range B, (mixed P (b*L) ((b+1)*L)).card) ≤ (turns P).card := by
  let t (a : ℂ × ℂ) := tick P a.1 a.2 / L
  calc
    _ ≤ ∑ b ∈ range B, ((turns P).filter fun a => t a = b).card := by
      apply sum_le_sum
      intro b _
      apply card_le_card_of_surjOn Prod.fst
      intro x hx
      obtain ⟨y,hy,hl,hu⟩ := mixed_turn hp hx
      exact ⟨(x,y),mem_filter.mpr ⟨hy,Nat.div_eq_of_lt_le hl hu⟩,rfl⟩
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

end Directions.Wiring.Sectors
