module

public import Addenda.Results.JamisonFinite
public import Directions.Occupancy.Concurrency
public import Directions.Occupancy.Shapes

/-!
# Embedding the labeled real plane in the complex affine plane
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Actual

open scoped Classical
open Scale Transfer Gauge Atlas
variable {ι : Type} [Fintype ι] {f : ι → ℂ} {P Q : Finset ℂ} {a b c : ℂ} {n m : ℕ}

def xs (f : ι → ℂ) (i : ι) : ℂ := (f i).re
def ys (f : ι → ℂ) (i : ι) : ℂ := (f i).im

omit [Fintype ι] in
theorem real_bracket (f : ι → ℂ) (i j k l : ι) :
    bracket (xs f) (ys f) i j k l = ↑(det (f i-f j) (f k-f l)) := by
  simp only [bracket,xs,ys,det,sub_re,sub_im,ofReal_sub,ofReal_mul]
  ring

omit [Fintype ι] in
theorem real_wedge (f : ι → ℂ) (i j k : ι) :
    wedge (xs f) (ys f) i j k = ↑(turn (f i) (f j) (f k)) :=
  real_bracket f j i k i

theorem real_proper (hf : Function.Injective f) (hg : General (univ.image f)) :
    Proper univ (xs f) (ys f) := by
  constructor
  · intro i _ j _ he he'
    exact hf (Complex.ext (ofReal_injective he) (ofReal_injective he'))
  intro i hi j hj k hk hn hn' hn''
  rw [real_wedge]
  exact ofReal_ne_zero.mpr (hg.turn_ne (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
    (mem_image_of_mem _ hk) (hf.ne hn) (hf.ne hn') (hf.ne hn''))

theorem real_count (hf : Function.Injective f) (hg : General (univ.image f)) :
    (rays univ (xs f) (ys f)).card ≤ (lines (univ.image f)).card := by
  rw [card_lines]
  let r (p : ι × ι) := code (f p.1-f p.2)
  have hs : (edges univ).image r ⊆ codes (univ.image f) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,hj,hn⟩ := edges_mem.mp hp
    exact code_sub_mem (mem_image_of_mem f hi) (mem_image_of_mem f hj) (hf.ne hn)
  apply le_trans _ (card_le_card hs)
  unfold rays
  apply Atlas.image_le
  intro p hp q hq he
  obtain ⟨hi,hj,hn⟩ := edges_mem.mp hp
  obtain ⟨hk,hl,hn'⟩ := edges_mem.mp hq
  apply (real_proper hf hg).sep.complete hi hj hk hl hn hn'
  rw [real_bracket,(code_eq_iff_det (sub_ne_zero.mpr (hf.ne hn))
    (sub_ne_zero.mpr (hf.ne hn'))).mp he,ofReal_zero]

theorem real_sample (hf : Function.Injective f) (hg : General (univ.image f))
    (hn : 2 < Fintype.card ι)
    (hm : 2*(lines (univ.image f)).card+2 < Tight.width (Fintype.card ι)) :
    sample (xs f) (ys f) := by
  have hp := real_proper hf hg
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp
    (show 2 < (univ : Finset ι).card by simpa using hn)
  have hc := real_count hf hg
  refine ⟨hp,⟨i,hi,j,hj,k,hk,hp.gen _ hi _ hj _ hk hij hik hjk⟩,?_⟩
  rw [short,card_univ]
  omega

theorem list_of_card (h : P.card=n) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧ univ.image f=P := by
  let e := (equivFinOfCardEq h).symm
  refine ⟨fun i => (e i : ℂ),Subtype.val_injective.comp e.injective,?_⟩
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  exact fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩

end Actual

end Directions
