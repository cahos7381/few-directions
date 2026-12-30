/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowOrder

/-!
# No repeated direction at a triangle-free vertex of a block
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

theorem slope_of_level (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    {a : ℝ} (h : level a x = level a y) : slope x y = a := by
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hn) with ht|ht
  · exact le_antisymm
      (le_of_not_gt fun hu => ((level_lt_right ht).1.mpr hu).ne h)
      (le_of_not_gt fun hu => ((level_lt_right ht).2.mpr hu).ne h.symm)
  rw [slope_symm]
  exact le_antisymm
    (le_of_not_gt fun hu => ((level_lt_right ht).1.mpr hu).ne h.symm)
    (le_of_not_gt fun hu => ((level_lt_right ht).2.mpr hu).ne h)

theorem shared_tick (hp : Clean P) (h : Edge P t x y) (g : Edge P t x z) (hn : y ≠ z) :
    tick P y z = t := by
  have he := hp.level_eq h.fst h.snd h.ne
  have hf := hp.level_eq g.fst g.snd g.ne
  rw [← h.same g] at hf
  have hs := slope_of_level hp h.snd g.snd hn (he.symm.trans hf)
  rw [tick,hs]
  exact h.at_tick

theorem Clear.unique (h : Clear P i j x) (hp : Clean P) (ht : i ≤ t) (ht' : t < j)
    (he : Edge P t x y) (hf : Edge P t x z) : y = z := by
  by_contra hn
  apply h _ he.snd _ hf.snd
  · exact ⟨he.ne,by rw [he.at_tick];exact ⟨ht,ht'⟩⟩
  · exact ⟨hf.ne,by rw [hf.at_tick];exact ⟨ht,ht'⟩⟩
  exact ⟨hn,by rw [shared_tick hp he hf hn];exact ⟨ht,ht'⟩⟩

theorem Clear.size (h : Clear P i j x) (hp : Clean P) (hx : x ∈ P) (ha : A ⊆ P)
    (he : ∀ y ∈ A, Link P i j x y) : A.card ≤ j-i := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (tick P x)
  · exact fun y hy => mem_Ico.mpr (he y hy).2
  intro y hy z hz heq
  exact h.unique hp (he z hz).2.1 (he z hz).2.2
    ⟨hx,ha hy,(he y hy).1,heq⟩ ⟨hx,ha hz,(he z hz).1,rfl⟩

theorem Pair.edge (h : Pair P i j e) (he : tick P e.1 e.2 = t) : Edge P t e.1 e.2 :=
  ⟨h.left,h.right,(link h.cross).1,he⟩

theorem Pair.fst_inj (h : Pair P i j e) (g : Pair P i j f) (hp : Clean P)
    (he : tick P e.1 e.2 = t) (hf : tick P f.1 f.2 = t) (hl : e.1=f.1) : e = f := by
  have ht := h.cross.2
  have hh := g.edge hf
  rw [he] at ht
  rw [← hl] at hh
  exact Prod.ext hl (h.first.unique hp ht.1 ht.2 (h.edge he) hh)

theorem Pair.snd_inj (h : Pair P i j e) (g : Pair P i j f) (hp : Clean P)
    (he : tick P e.1 e.2 = t) (hf : tick P f.1 f.2 = t) (hl : e.2=f.2) : e = f := by
  have ht := h.cross.2
  have hh := (g.edge hf).flip
  rw [he] at ht
  rw [← hl] at hh
  exact Prod.ext (h.second.unique hp ht.1 ht.2 (h.edge he).flip hh) hl

end Directions.BandGap.Lift.SpanCount
