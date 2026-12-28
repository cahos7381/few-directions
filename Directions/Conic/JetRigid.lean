module

public import Directions.Conic.JetBoundary

/-!
# The rigidity problem is equivalent to finding one more point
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

theorem full_of_fits (hg : General P) (hf : fits P) (hn : 3≤P.card)
    (hm : (lines P).card+2 < 2*P.card) :
    ∃ B, P⊆B ∧ General B ∧ codes B=codes P ∧ B.card=(lines P).card := by
  obtain ⟨L,hL⟩ := hf
  have hp : 0<(lines P).card := lt_of_lt_of_le (by omega) (lower hg hn)
  let B := (roots (lines P).card).image L.symm
  have hb : B.card=(lines P).card := by
    rw [show B=_ from rfl,card_image_of_injective _ L.symm.injective,card_roots hp]
  have hs : P⊆B := by
    intro x hx
    exact mem_image.mpr ⟨L x,hL (mem_image_of_mem L hx),L.symm_apply_apply x⟩
  have he : B.image L=roots (lines P).card := by
    simp [B,image_image,Function.comp_def]
  obtain ⟨h₁,h₂,_⟩ := Wiring.dense_polygon hp (by have := lower hg hn;omega : (lines P).card+2<2*B.card) he.subset
  rw [card_lines,card_lines] at h₂
  exact ⟨B,hs,h₁,(eq_of_subset_of_card_le (codes_mono hs) h₂.le).symm,hb⟩

theorem complete.full_iff (hc : complete P A) (hn : 2500≤P.card)
    (hm : (lines P).card+2<2*P.card) :
    fits P ↔ A.card=(lines P).card := by
  constructor
  · intro hf
    obtain ⟨B,hb,hg,he,hs⟩ := full_of_fits (hc.gen.mono hc.sub) hf (by omega) hm
    exact le_antisymm (hc.upper (by omega))
      (hs.ge.trans (card_le_card (hc.maximum hb hg he.subset)))
  intro h
  obtain ⟨L,hL⟩ := equal_case hc.gen (hn.trans (card_le_card hc.sub)) (hc.card_dirs.trans h.symm)
  rw [hc.card_dirs] at hL
  exact ⟨L,(image_mono L hc.sub).trans hL⟩

def rigid_above (N : ℕ) := ∀ A : Finset ℂ,General A → N≤A.card →
  2*(lines A).card+3<3*A.card → fits A

def add_above (N : ℕ) := ∀ A : Finset ℂ,General A → N≤A.card →
  2*(lines A).card+3<3*A.card → A.card<(lines A).card →
  ∃ x∉A,2*slack A<(hits A x).card

theorem reduction (hn : 2500≤n) : rigid_above n ↔ add_above n := by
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
  apply (hc.full_iff (by omega) (by omega)).mpr
  have hu := hc.upper (by omega)
  have hv := card_le_card hc.sub
  have hh := hc.card_dirs
  by_contra he
  obtain ⟨x,hx,hw⟩ := h A hc.gen (by omega) (by omega) (by omega)
  exact (hc.few hx).not_gt hw

theorem grows_size : grows P q ↔ General (insert q P) ∧
    (lines (insert q P)).card=(lines P).card := by
  rw [grows,card_lines,card_lines]
  exact and_congr_right fun _ => ⟨fun he => congrArg card he,
    fun he => (eq_of_subset_of_card_le (codes_mono (subset_insert ..)) he.le).symm⟩

theorem geometric (hc : complete P A) :
    P⊆A ∧ General A ∧ (lines A).card=(lines P).card ∧
    ∀ B : Finset ℂ,P⊆B → (General B ∧ (lines B).card=(lines P).card ↔ B⊆A) := by
  refine ⟨hc.sub,hc.gen,hc.card_dirs,?_⟩
  intro B hs
  rw [card_lines,card_lines]
  constructor
  · rintro ⟨hg,he⟩
    exact hc.maximum hs hg (eq_of_subset_of_card_le (codes_mono hs) he.le).ge
  intro hb
  exact ⟨hc.gen.mono hb,congrArg card (Subset.antisymm
    ((codes_mono hb).trans hc.dirs.subset) (codes_mono hs))⟩

theorem grow_test (hg : General P) (hq : q∉P) (hs : 2*slack P<P.card) :
    grows P q ↔ 2*slack P<(hits P q).card := by
  refine ⟨fun h => ?_,threshold hg hq⟩
  apply hs.trans_le
  exact card_le_card (fun x hx => mem_hits.mpr ⟨hx,(grows_iff hg hq).mp h x hx⟩)

theorem unique (hg : General P) (hn : 3≤P.card) (hm : 2*(lines P).card+2≤3*P.card) :
    ∃! A : Finset ℂ,
      P⊆A ∧ General A ∧ (lines A).card=(lines P).card ∧
      ∀ B : Finset ℂ,P⊆B → (General B ∧ (lines B).card=(lines P).card ↔ B⊆A) := by
  obtain ⟨A,hc,_⟩ := completion hg (by omega) (by unfold slack;omega)
  refine ⟨A,geometric hc,?_⟩
  rintro B ⟨hb,hg',he,hm'⟩
  exact Subset.antisymm (((geometric hc).2.2.2 B hb).mp ⟨hg',he⟩)
    ((hm' A hc.sub).mp ⟨hc.gen,hc.card_dirs⟩)

end Jet

end Directions
