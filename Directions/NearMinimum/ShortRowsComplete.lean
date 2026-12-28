module

public import Directions.NearMinimum.ShortRowsOrbit

/-!
# Classification with an additive allowance in the record count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Config
variable (cfg : Config P I T)
include cfg

theorem narrow (hn : 2*s+10<P.card) (hc : (data P I T).card≤P.card+s) :
    Narrow P I T (s+3) := by
  rw [size] at hc
  exact ⟨cfg,by omega,by omega⟩

theorem classify_short (hn : 2*s+10<P.card) (hr : 2*s+19≤I.card)
    (hc : (data P I T).card ≤ P.card+s) :
    ∃ (F : PlaneMap) (Y : Finset ℂ) (l : ℕ), P.image F ⊆ Y ∧ I.card≤l ∧ l ∣ Y.card ∧
      (data P I T).card=Y.card ∧ modelRows Y I (transform F T) l 1 := by
  have hh := (cfg.narrow hn hc).all (by omega)
  obtain ⟨F,f,hf,hx⟩ := standard_form cfg.gen (by omega) hh
  have hp := card_image_of_injective P F.injective
  have ht : (colors (P.image F) I (transform F T)).card ≤ (P.image F).card+s := by
    rwa [color_move,hp,←size]
  have hn' : 2*s+10 < (P.image F).card := by rwa [hp]
  have hf' : ∀ x ∈ P.image F, f x := by
    intro x hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact hx _ hy
  have hu := Board.only_circle (cfg.move F) hf hf' hn' hr ht
  obtain ⟨Y,l,hs,hl,hd,he,hm⟩ := Board.rotate_hull (cfg.move F) hu hn' hr ht
  rw [color_move,←size] at he
  exact ⟨F,Y,l,hs,hl,hd,he,hm⟩

theorem enlarge (hs : P ⊆ Y) (hg : General Y) : Config Y I T where
  gen := hg
  proper i hi := by
    obtain ⟨ha,hb,hc,hd⟩ := cfg.proper i hi
    exact ⟨hs ha,hs hb,hs hc,hd⟩
  unique := cfg.unique

theorem fitted (F : PlaneMap) (hs : P.image F ⊆ Y) (hm : modelRows Y I (transform F T) l 1) :
    (data P I T).card ≤ Y.card := by
  have hu := hm.1
  have hg := Phase.UnitSet.general (show Phase.UnitSet Y from hu)
  have ht := hm.bound ((cfg.move F).enlarge hs hg)
  rw [one_mul] at ht
  rw [size,←color_move F]
  apply le_trans _ ht
  apply card_le_card
  intro w hw
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hp,hn⟩ := at_row.mp he
  exact in_colors hi (hs hp) hn

theorem short_iff (hn : 2*s+10<P.card) (hr : 2*s+19≤I.card) :
    (data P I T).card ≤ P.card+s ↔
      ∃ (F : PlaneMap) (Y : Finset ℂ) (l : ℕ), P.image F ⊆ Y ∧ Y.card≤P.card+s ∧
        I.card≤l ∧ l ∣ Y.card ∧ modelRows Y I (transform F T) l 1 := by
  constructor
  · intro hc
    obtain ⟨F,Y,l,hs,hl,hd,he,hm⟩ := cfg.classify_short hn hr hc
    exact ⟨F,Y,l,hs,he ▸ hc,hl,hd,hm⟩
  rintro ⟨F,Y,l,hs,hy,_,_,hm⟩
  exact (cfg.fitted F hs hm).trans hy

end Config

end CompleteViews

end Directions
