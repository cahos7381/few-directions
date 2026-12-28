module

public import Directions.Reduction.JamisonUngar

/-!
# All deletions of an odd extremal set keep the same slope list
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

structure Sharp (P : Finset ℂ) (h : ℕ) : Prop where
  proj : sep P
  nonline : ¬Collinear ℝ (P : Set ℂ)
  pos : 0 < h
  size : P.card = 2*h+1
  dirs : (slopeSet P).card = 2*h

theorem slopes_eq (hp : sep P) : (slopeSet P).card = (codes P).card := by
  have hi (z : ℂ) (hz : z∈codes P) : wrap (chart z) = z := by
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hz
    exact hp.code_at (show Edge P (tick P y x) y x from ⟨hy,hx,hn.symm,rfl⟩)
  exact card_image_of_injOn (fun x hx y hy he => by rw [←hi _ hx,←hi _ hy,he])

theorem Sharp.remaining (H : Sharp P h) (hp : p∈P) : (P.erase p).card = 2*h := by
  rw [card_erase_of_mem hp,H.size]
  omega

theorem Sharp.sep_del (H : Sharp P h) (p : ℂ) : sep (P.erase p) :=
  Set.InjOn.mono (coe_subset.mpr (erase_subset p P)) H.proj

theorem Sharp.nonline_del (H : Sharp P h) (hp : p∈P) :
    ¬Collinear ℝ (↑(P.erase p) : Set ℂ) := by
  intro hc
  have hh := H.remaining hp
  have ht := H.pos
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (P.erase p).card by omega)
  let i := tick P x y
  have aux (z : ℂ) (hz : z ∈ P.erase p) (hxz : x≠z) : Edge P i x z := by
    have h : Collinear ℝ ({x,y,z} : Set ℂ) :=
      hc.subset (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)))
    have he := (collinear_iff_code hxy hxz).mp h
    exact ⟨mem_of_mem_erase hx,mem_of_mem_erase hz,hxz,by unfold i tick slope;rw [he]⟩
  have he (a : ℂ) (ha : a∈P.erase p) (b : ℂ) (hb : b∈P.erase p) (hne : a≠b) : Edge P i a b := by
    rcases eq_or_ne x a with rfl|ha'
    · exact aux _ hb hne
    rcases eq_or_ne x b with rfl|hb'
    · exact (aux _ ha hne.symm).flip
    exact H.proj.join (aux _ ha ha') (aux _ hb hb') hne
  have := H.proj.line_bound H.nonline (erase_subset p P) he (by omega)
  rw [H.dirs] at this
  omega

theorem Sharp.slopes_del (H : Sharp P h) (hp : p∈P) :
    slopeSet (P.erase p) = slopeSet P := by
  refine eq_of_subset_of_card_le (image_mono chart (codes_mono (erase_subset p P))) ?_
  rw [H.dirs,slopes_eq (H.sep_del p),←H.remaining hp]
  exact Ungar.even (H.nonline_del hp) (H.remaining hp)

end Median

end Directions
