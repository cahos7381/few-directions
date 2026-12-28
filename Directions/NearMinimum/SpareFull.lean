module

public import Directions.NearMinimum.SpareSecant

/-!
# Recovering full fans and the parity obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hidden

open Chord Solo Twin

variable {P A B : Finset ℂ} {p x y c : ℂ} {h r : ℕ}

theorem Restored.covers (a : Restored P B p h) (hh : h ≤ B.card+1)
    (hx : x ∈ roots h) : x ∈ P ∨ -x ∈ P := by
  by_cases hb : x ∈ B
  · exact a.cover _ hb
  have hs := card_sdiff_add_card_eq_card a.poly.sub
  rw [card_roots a.pos] at hs
  have hneg : -x ∈ B := by
    by_contra hn
    have he := card_le_one.mp (by omega : (roots h \ B).card ≤ 1)
      _ (mem_sdiff.mpr ⟨Moving.neg_root a.pos a.even hx,hn⟩) _ (mem_sdiff.mpr ⟨hx,hb⟩)
    exact unit_ne (roots_unit a.pos hx) (neg_eq_self.mp he)
  simpa only [neg_neg,or_comm] using a.cover _ hneg

theorem Restored.inj (a : Restored P B p h) (hh : h ≤ B.card+1)
    (hn : (lateral h p).card = 0) (e : External h p) : Set.InjOn (fan p) ↑(roots h) := by
  have hd {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h)
      (hs : x ∈ heads h p) (hc : Through p x y) : False := by
    have hu := roots_unit a.pos hx
    have hop : y = -x := by
      by_contra hh'
      have h' : x ∈ lateral h p := mem_filter.mpr ⟨hs,by rwa [hc.partner_eq hu a.off]⟩
      rw [card_eq_zero.mp hn] at h'
      exact notMem_empty _ h'
    have he : fan p (-x) = fan p x := by
      rw [←hop,hc.swap.fan_eq (roots_unit a.pos hy) a.off,hc.fan_eq hu a.off,mul_comm]
    rcases a.covers hh hx with h|h
    · exact Filling.axis_excluded a.general a.hp a.hn a.nz a.off h hu he
    exact Filling.axis_excluded a.general a.hp a.hn a.nz a.off h (by rw [norm_neg,hu])
      (by rwa [neg_neg,eq_comm])
  intro x hx y hy hxy
  by_contra hne
  have hc := secant_of_fan a.off (roots_unit a.pos hx) (roots_unit a.pos hy) hne hxy
  rcases e.orient hx hy hne hc with h|h
  · exact hd hx hy h hc
  exact hd hy hx h hc.swap

theorem cover_fan (hp : p ∈ P) (hn : -p ∈ P) (ho : ‖p‖ ≠ 1)
    (hu : ‖x‖ = 1) (hx : x ∈ P ∨ -x ∈ P) : fan p x ∈ codes P := by
  have he : x ≠ p := fun h => ho (h ▸ hu)
  rcases hx with h|h
  · exact code_sub_mem h hp he
  rw [←neg_neg x,Filling.neg_fan]
  exact code_sub_mem h hn (neg_injective.ne he)

theorem Restored.full (a : Restored P B p h) (hl : 2 < h) (hh : h ≤ B.card+1)
    (hn : (lateral h p).card = 0) (e : External h p)
    (hs : P ⊆ Twin.config h p) : (codes P).card+2 = 2*h := by
  have v : Twin.Valid h p :=
    ⟨hl,a.even,a.off,general_opposite a.pos a.even a.nz a.off (a.inj hh hn e),a.packet.1⟩
  have he : codes P = codes (Twin.config h p) := by
    refine Subset.antisymm (codes_mono hs) ?_
    rw [v.codes_eq]
    apply union_subset
    · rw [←v.dirs,v.regular.dirs,←a.poly.dirs]
      exact (codes_mono (subset_insert p B)).trans a.included
    exact image_subset_iff.mpr fun y hy =>
      cover_fan a.hp a.hn a.off (roots_unit a.pos hy) (a.covers hh hy)
  have hc := v.direction_count
  rw [card_lines,←he,v.card] at hc
  omega

theorem Restored.three (a : Restored P B p h) (hl : 2 < h)
    (hs : P ⊆ Twin.config h p) (hb : B.card+1 = P.card)
    (hm : (codes P).card+3 = 2*P.card) :
    ∃ r, h = 4*r ∧ 3 ∣ h ∧ h ≤ P.card+2 ∧ (innerPoints P).card ≤ 2*(r-1) := by
  obtain ⟨r,c,w,hr⟩ := a.count
  split at hr
  next h' => exact ⟨r,h'.1,h'.2,by omega,w.inner_le a.general hs a.even⟩
  next h' =>
    have hw := w.bound
    rw [ite_eq_right h'] at hw
    have := a.full hl (by omega) (by omega) w.external hs
    omega

end Hidden

end Directions
