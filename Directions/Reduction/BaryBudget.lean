module

public import Directions.Reduction.BaryCover

/-!
# Endpoint cost beyond a fixed family of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem budget (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hs : S ⊆ P) (hc : inside P (S.erase x) D) (ht : activeSet P t ⊆ S)
    (hx : x ∈ activeSet P t) (hy : y ∈ activeSet P t) (hne : x ≠ y)
    (he : slope x y = t) : r+2*D.card+1 ≤ S.card := by
  have h := forced hp hs ht hx hy hne he
  have hl := card_pos.mpr (show S.Nonempty from ⟨x,ht hx⟩)
  by_contra! hn
  rw [shifted hp hr hd hc (by rw [card_erase_of_mem (ht hx)];omega),map_zero,eval_zero] at h
  exact h rfl

theorem partner (hp : Regular P) (ht : t ∈ slopeSet P) (hx : x ∈ activeSet P t) :
    ∃ y ∈ activeSet P t, x ≠ y ∧ slope x y = t := by
  have h := (active_iff hp).mp hx
  have he : t ∈ seen P x := by
    by_contra hh
    exact h.2 ((weight_root hp h.1 t).mpr (mem_sdiff.mpr ⟨ht,hh⟩))
  obtain ⟨y,hy,hd⟩ := mem_image.mp he
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact ⟨y,active_of_edge hp hy h.1 hne ((slope_symm y x).trans hd),hne.symm,hd⟩

theorem priced (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hs : S ⊆ P) (hc : inside P S D) (ht : t ∈ D)
    (hx : x ∈ activeSet P t) :
    r + 1 + 2*(D.filter (fun u => x ∉ activeSet P u)).card ≤ S.card := by
  obtain ⟨y,hy,hne,he⟩ := partner hp (hd ht) hx
  rw [add_right_comm]
  apply budget hp hr (Subset.trans (filter_subset _ D) hd) hs _ (hc _ ht) hx hy hne he
  intro u hu a ha
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  exact mem_erase.mpr ⟨fun e => hn (e ▸ ha),hc _ hu ha⟩

theorem tight_zero (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (hc : inside P S D) (ht : t ∈ slopeSet P) (ho : t ∉ D)
    (ha : activeSet P t ⊆ S) (hn : S.card ≤ r+2*D.card+1) :
    mix P S 0 = 0 := by
  have he : inside P S (insert t D) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ha
    exact hc _ hu
  apply shifted hp hr (insert_subset ht hd) he
  rw [card_insert_of_notMem ho];omega

end Bary

end Directions
