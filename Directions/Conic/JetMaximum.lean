module

public import Directions.Conic.JetJoint
public import Directions.Conic.SpinFill

/-!
# The largest completion and a bound on its size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem lower (hp : General P) (hn : 3≤P.card) : P.card ≤ (lines P).card := by
  obtain ⟨L,h⟩ := shear_separates P
  have hc := card_image_of_injective P L.injective
  have he := Turn.n_lower (show Regular (P.image L) from ⟨hp.image_affine L,h⟩) (by omega)
  rwa [hc,card_lines_affine] at he

theorem complete.sub (hc : complete P A) : P⊆A := hc.1
theorem complete.gen (hc : complete P A) : General A := hc.2.1
theorem complete.dirs (hc : complete P A) : codes A=codes P := hc.2.2.1
theorem complete.card_dirs (hc : complete P A) : (lines A).card=(lines P).card := by
  rw [card_lines,card_lines,hc.dirs]

theorem complete.upper (hc : complete P A) (hn : 3≤P.card) : A.card≤(lines P).card := by
  rw [←hc.card_dirs]
  exact lower hc.gen (hn.trans (card_le_card hc.sub))

theorem inherit (hs : P⊆B) (hg : General B) (hd : codes B⊆codes P)
    (hx : x∈B) : grows P x := by
  have ha := insert_subset hx hs
  exact ⟨hg.mono ha,Subset.antisymm ((codes_mono ha).trans hd) (codes_mono (subset_insert ..))⟩

theorem complete.maximum (hc : complete P A) (hs : P⊆B) (hg : General B)
    (hd : codes B⊆codes P) : B⊆A :=
  fun x hx => (hc.2.2.2 x).mpr (inherit hs hg hd hx)

theorem complete.saturated (hc : complete P A) (hx : x∉A) : ¬grows A x := by
  intro he
  have hh := hc.maximum (hc.sub.trans (subset_insert _ _)) he.1
    (he.2.trans hc.dirs).subset
  exact hx (hh (mem_insert_self ..))

theorem complete.few (hc : complete P A) (hx : x∉A) :
    (hits A x).card ≤ 2*slack A :=
  le_of_not_gt fun h => hc.saturated hx (threshold hc.gen hx h)

theorem complete.same (hc : complete P A) (hs : P⊆B) (hb : B⊆A) : complete B A := by
  have he := Subset.antisymm (codes_mono hb)
    (hc.dirs.subset.trans (codes_mono hs))
  refine ⟨hb,hc.gen,he.symm,fun x => ⟨fun hx => inherit hb hc.gen he.symm.subset hx,?_⟩⟩
  intro h
  exact hc.maximum (hs.trans (subset_insert ..)) h.1
    (h.2.trans (he.trans hc.dirs)).subset (mem_insert_self ..)

end Jet

end Directions
