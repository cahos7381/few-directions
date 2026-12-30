module

public import Addenda.Counting.SpectCatalogue

/-!
# From a continuously varying pole to continuum many affine classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical
open Cardinal

namespace Spectrum

variable {O P A B X : Finset ℂ} {D : Set (Finset ℂ)} {h n m k j d r : ℕ}
variable {p q u v x y z t w : ℂ}

open Moving

theorem upper (n d m : ℕ) : Cardinal.mk (classes n d m) ≤ 𝔠 := by
  have hs : classes n d m ⊆ Set.range affineClass := by
    rintro _ ⟨P,_,_,_,_,_,_,_,_,_,rfl⟩
    exact ⟨P,rfl⟩
  exact (mk_le_mk_of_subset hs).trans (mk_range_le.trans
    (by rw [mk_finset_of_infinite,mk_complex]))

theorem many {s : Set ℝ} {f : ℝ → ℂ} (hh : 7 ≤ h)
    (hs : Cardinal.mk s = 𝔠) (hi : Set.InjOn f s)
    (he : ∀ r ∈ s, affineClass (Twin.config h (f r)) ∈ classes n d m) :
    Cardinal.mk (classes n d m) = 𝔠 := by
  have h₀ : 0 < h := by omega
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit h₀ hx
  have ha := span_plane hu.general (by rw [card_roots h₀];omega)
  let g : s → classes n d m := fun i => ⟨_,he i i.property⟩
  have hf (C : classes n d m) : Cardinal.mk (g ⁻¹' {C}) ≤ ℵ₀ := by
    obtain ⟨P,_,_,_,_,_,_,_,_,_,hP⟩ := C.property
    have ht : Finite ↥(g ⁻¹' {C}) := by
      apply finite_marked ha P (fun x => f (x.val : ℝ)) (fun x => Twin.config h (f x.val))
      · exact fun x y h => Subtype.ext (Subtype.ext (hi x.val.property y.val.property h))
      · exact fun _ => Twin.sub
      · exact fun _ => Twin.pos_mem
      intro i
      have h : g i.val = C := i.property
      exact (congrArg Subtype.val h).trans hP.symm
    exact (mk_lt_aleph0 _).le
  apply le_antisymm (upper n d m)
  by_contra! h
  have hv := mk_le_mk_mul_of_mk_preimage_le g hf
  rw [hs] at hv
  exact (mul_lt_of_lt aleph0_lt_continuum.le h aleph0_lt_continuum).not_ge hv

theorem good (hh : 40 < h) (hv : Even h) (hg : General (Twin.config h p))
    (hn : p ≠ 0) (ho : ‖p‖ ≠ 1) : Hidden.Pair (Twin.config h p) (roots h) p h :=
  ⟨hh,hv,OneLayer.of_dense (by omega) (Subset.refl _)
    (by rw [card_roots (by omega : 0 < h)];omega),hg,rfl,hn,ho⟩

theorem valid (a : Hidden.Pair P (roots h) p h)
    (hl : (lines P).card + d = 2*(h+2)) (he : count P 6 = m) :
    affineClass P ∈ classes (h+2) d m := by
  have hb := a.card
  rw [card_roots a.pos] at hb
  have hs := a.large
  have ha : 7 ≤ (roots h).card := by rw [card_roots a.pos];omega
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit a.pos hx
  have hc := ((as_pair a).full (by omega) (out_pair a)).curve
  refine ⟨P,roots h,hb,a.gen,hl,a.sub,hc,a.card,?_,he,rfl⟩
  have hq : P = figure (roots h) p := a.eq
  rw [hq]
  exact (figures hu ha (by rw [←hq];exact a.gen) a.nz a.off).1


theorem excise {s : Set ℝ} {f : ℝ → ℂ}
    (hs : Cardinal.mk s = 𝔠) (hi : Set.InjOn f s) (U : Finset ℂ) :
    ∃ t ⊆ s, Cardinal.mk t = 𝔠 ∧ ∀ r ∈ t, f r ∉ U := by
  let B := {r ∈ s | f r ∈ U}
  have hb : B.Finite := (finite_toSet U).of_injOn (fun _ hx => hx.2) (hi.mono fun _ hx => hx.1)
  have hn : s.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hs.symm ▸ aleph0_lt_continuum.le))
  exact ⟨s \ B,Set.sdiff_subset,(mk_sdiff_eq_left_of_finite hn hb).trans hs,
    fun _ hr he => hr.2 ⟨hr.1,he⟩⟩

end Spectrum

end Trace

end Directions
