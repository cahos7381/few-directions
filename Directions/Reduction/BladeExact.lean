module

public import Directions.Reduction.BladeResidue

/-!
# The completion equivalence from five points onwards
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blade

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b : ℂ} {t c d u v : ℝ} {n m k : ℕ}
  {W : ℂ → ℝ[X]}

theorem full_iff (hc : complete P A) (hn : 5≤P.card)
    (hm : (lines P).card+2<2*P.card) :
    fits P ↔ A.card=(lines P).card := by
  constructor
  · intro hf
    obtain ⟨B,hb,hg,he,hs⟩ := full_of_fits (hc.gen.mono hc.sub) hf (by omega) hm
    exact le_antisymm (hc.upper (by omega))
      (hs.ge.trans (card_le_card (hc.maximum hb hg he.subset)))
  intro h
  obtain ⟨L,hL⟩ := equal hc.gen (hn.trans (card_le_card hc.sub)) (hc.card_dirs.trans h.symm |>.le)
  rw [hc.card_dirs] at hL
  exact ⟨L,(image_mono L hc.sub).trans hL⟩

theorem reduction (hn : 5≤n) : rigid_above n ↔ add_above n := by
  constructor
  · intro h A hg ha hm hx
    obtain ⟨B,hb,hg',he,hs⟩ := full_of_fits hg (h A hg ha hm) (by omega) (by omega)
    have hlt : A.card<B.card := by omega
    obtain ⟨x,hx',hx''⟩ := exists_of_ssubset (show A⊂B from ⟨hb,
      fun hle => hlt.not_ge (card_le_card hle)⟩)
    have h := (grows_iff hg hx'').mp (inherit hb hg' he.subset hx')
    have hh : A⊆hits A x := fun y hy => mem_hits.mpr ⟨hy,h _ hy⟩
    refine ⟨x,hx'',lt_of_lt_of_le ?_ (card_le_card hh)⟩
    unfold slack
    omega
  intro h P hg hp hm
  obtain ⟨A,hc,_⟩ := completion hg (by omega) (by unfold slack;omega)
  apply (full_iff hc (by omega) (by omega)).mpr
  have hu := hc.upper (by omega)
  have hv := card_le_card hc.sub
  have hh := hc.card_dirs
  by_contra he
  obtain ⟨x,hx,hw⟩ := h A hc.gen (by omega) (by omega) (by omega)
  exact (hc.few hx).not_gt hw

end Blade

end Directions
