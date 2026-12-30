module

public import Lift30.Background.Structure.PolarFrame

/-!
# Both deletion models give exactly 2n-2 directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Trim

variable {p x y u v : ℂ} {h : ℕ}

namespace Frame

theorem full (a : Frame h p x y) : both (cut h x y) = roots h := by
  apply Subset.antisymm (double a.pos a.even (show cut h x y ⊆ roots h from sdiff_subset))
  intro z hz
  rw [mem_both,mem_cut,mem_cut]
  have h := Moving.neg_root a.pos a.even hz
  have hn := unit_ne (roots_unit a.pos hz)
  by_cases he : z = x
  · exact Or.inr ⟨h,fun e => hn (neg_eq_self.mp (e.trans he.symm)),
      fun e => a.diff (he.symm.trans (neg_inj.mp e))⟩
  by_cases hf : z = -y
  · exact Or.inr ⟨h,fun e => a.diff (e.symm.trans (neg_eq_iff_eq_neg.mpr hf)),
      fun e => hn (neg_eq_self.mp (e.trans hf.symm))⟩
  exact Or.inl ⟨hz,he,hf⟩

theorem holes (a : Frame h p x y) : ({x,-y} : Finset ℂ) ⊆ roots h :=
  insert_subset a.left (singleton_subset_iff.mpr (Moving.neg_root a.pos a.even a.right))

theorem count (a : Frame h p x y) : (cut h x y).card+2 = h := by
  have hh := card_sdiff_add_card_eq_card a.holes
  rwa [card_pair a.separate,card_roots a.pos] at hh

theorem layer (a : Frame h p x y) : OneLayer (cut h x y) h :=
  OneLayer.of_dense a.pos sdiff_subset (by have := a.count;have := a.large;omega)

theorem general (a : Frame h p x y) : General (model h p x y) := by
  rcases a.kind with b|b
  · exact b.general.mono (parent p a.layer.sub)
  apply Trim.general (fun _ hx => roots_unit a.pos (a.layer.sub hx)) a.nz a.off
  · intro u hu v hv hn hc
    rcases b.only _ (a.layer.sub hu) _ (a.layer.sub hv) hc hn with h|h
    · exact (mem_cut.mp hu).2.1 h.1
    exact (mem_cut.mp hv).2.1 h.2
  · intro u hu v hv hn hc
    rcases b.only _ (Moving.neg_root a.pos a.even (a.layer.sub hu)) _
      (Moving.neg_root a.pos a.even (a.layer.sub hv)) hc (neg_inj.not.mpr hn) with h|h
    · exact (mem_cut.mp hv).2.2 (neg_eq_iff_eq_neg.mp h.2)
    exact (mem_cut.mp hu).2.2 (neg_eq_iff_eq_neg.mp h.1)
  intro u hu hc
  have hr := a.layer.sub hu
  have hn : -u ≠ u := fun e => unit_ne (roots_unit a.pos hr) (neg_eq_self.mp e)
  rcases b.only _ (Moving.neg_root a.pos a.even hr) _ hr hc hn with h|h
  · exact a.separate (by rw [←h.1,←h.2])
  exact a.separate (by rw [←h.1,←h.2,neg_neg])

theorem pair (a : Frame h p x y) : Hidden.Pair (model h p x y) (cut h x y) p h :=
  ⟨a.large,a.even,a.layer,a.general,rfl,a.nz,a.off⟩

theorem card (a : Frame h p x y) : (model h p x y).card = h := a.pair.card.trans a.count

theorem mem (a : Frame h p x y) :
    u ∈ shared h p (cut h x y) ↔ u ∈ roots h ∧ ∃ v ∈ roots h, Through p u v := by
  rw [mem_shared,a.full]
  exact and_congr_right (fun hu => root_fan a.pos a.even a.off hu)

theorem old_card (a : Frame h p x y) (b : Twin.Valid h p) :
    (shared h p (cut h x y)).card = 2 := by
  obtain ⟨t,ht,s,hs,hn,ht',hs'⟩ := b.contacts
  have hh : shared h p (cut h x y) = {t,s} := by
    ext u
    rw [a.mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hu,v,hv,hc⟩
      have e : u = v := by
        by_contra he
        exact hc.forbidden b.general Twin.pos_mem (Twin.sub hu) (Twin.sub hv)
          (roots_unit a.pos hu) (roots_unit a.pos hv) b.off he
      subst v
      exact ht'.unique hs' hn hc
    rintro (rfl|rfl)
    · exact ⟨ht,_,ht,ht'⟩
    exact ⟨hs,_,hs,hs'⟩
  rw [hh,card_pair hn]

theorem new_card (a : Frame h p x y) (b : One h p x y) :
    (shared h p (cut h x y)).card = 3 := by
  obtain ⟨t,ht,ht'⟩ := b.tangent
  have hh : shared h p (cut h x y) = {t,x,y} := by
    ext u
    rw [a.mem,mem_insert,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hu,v,hv,hc⟩
      by_cases he : u = v
      · subst v
        apply Or.inl
        by_contra hn
        apply b.axis
        rw [ht'.code_eq hc (Ne.symm hn) a.nz]
        exact mul_mem_roots a.pos ht hu
      have := b.only _ hu _ hv hc he
      tauto
    rintro (rfl|rfl|rfl)
    · exact ⟨ht,_,ht,ht'⟩
    · exact ⟨a.left,_,a.right,b.secant⟩
    exact ⟨a.right,_,a.left,b.secant.swap⟩
  have hn : t ∉ ({x,y} : Finset ℂ) := by
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact a.diff (through_unique a.off (roots_unit a.pos ht) ht' b.secant)
    exact a.diff (through_unique a.off (roots_unit a.pos ht) b.secant.swap ht')
  rw [hh,card_insert_of_notMem hn,card_pair a.diff]

theorem directions (a : Frame h p x y) : (lines (model h p x y)).card = 2*h-2 := by
  have hh := identity a.pair
  rw [a.full,card_roots a.pos] at hh
  rcases a.kind with b|b
  · rw [a.old_card b,ite_eq_left b.axis] at hh
    omega
  rw [a.new_card b,ite_eq_right b.axis] at hh
  omega

end Frame

end Polar

end Directions
