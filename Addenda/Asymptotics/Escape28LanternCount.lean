module

public import Addenda.Asymptotics.Escape28Lantern

/-!
# A sparse grid of cells witnessing repeated velocities
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace Directions.BandGap.Escape28.Clock.Row

variable {α : Type} [Nonempty α] {R : Row α} {f : α → α} {q D K L T : ℕ}

def lit (R : Row α) (f : α → α) (K L T : ℕ) :=
  (range T ×ˢ range T).filter fun c => R.Cell f K L c.1 c.2

theorem cells_sparse (hq : 0 < q) (ht : horizon q K D ≤ T)
    (hr : CanRead R) (hd : R.Economical D L T) (f : α → α) :
    q*(R.lit f K L T).card < T^2 := by
  obtain ⟨V,hv,hn⟩ := hd
  obtain ⟨p,G,hp,hg,hj⟩ := hr V hv.1 T L
  let H (i : ℕ) := if R.lab i L ≤ K then G i else ∅
  have hh (i) (hi : i < T) : (H i).card ≤ K := by
    unfold H
    split
    · exact (hj i hi).1.trans (by assumption)
    simp
  let A := R.lit f K L T
  have ht' (a) (ha : a ∈ A) : a.1 < T ∧ a.2 < T := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp ha).1
    exact ⟨mem_range.mp h₁,mem_range.mp h₂⟩
  have ha (a) (h : a ∈ A) : ∃ x y z, R.Scene f L a.1 a.2 x y z := (mem_filter.mp h).2.2
  choose! x y z hs using ha
  let B (a) := (p (x a), p (y a))
  have hb : Set.InjOn B ↑A := by
    intro a ua b ub he
    have ha := hs a ua
    have hc := hs b ub
    have hx : x a = x b := hp (ha.left.mem hv (ht' a ua).1 (ht' a ua).2)
      (hc.left.mem hv (ht' b ub).1 (ht' b ub).2) (congrArg Prod.fst he)
    have hy : y a = y b := hp (ha.right.mem hv (ht' a ua).1 (ht' a ua).2)
      (hc.right.mem hv (ht' b ub).1 (ht' b ub).2) (congrArg Prod.snd he)
    rw [hx,hy] at ha
    exact Prod.ext (ha.index hc).1 (ha.index hc).2
  refine grid_sparse hq ht hg (card_image_le.trans hn) hh (moved p V f)
    (fun a h => (ht' a h).1) hb ?_
  intro a ua
  unfold H
  rw [ite_eq_left (mem_filter.mp ua).2.1]
  exact (hs a ua).record hv (ht' a ua).1 (ht' a ua).2 hp (hj _ (ht' a ua).1).2

end Directions.BandGap.Escape28.Clock.Row
