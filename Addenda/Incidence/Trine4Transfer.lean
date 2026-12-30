module

public import Addenda.Incidence.Trine4Deck
public import Addenda.Incidence.TrineCount

/-!
# Passing a family of triples to distinct affine classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

open Quartic Spectrum Chord

variable {U : Finset (Finset ℂ)}

theorem loss (hs : Y ⊆ roots h) (hc : Y.card=3) (he : ¬Clear Y) : Y ∈ failed h := by
  obtain ⟨e,hb,hm,hp,x,hx,hn⟩ := positive hc he
  obtain ⟨f,hl,ht,hf⟩ := identify hb hm hp hx hn
  have ha : Y.erase x ∈ powersetCard 2 (roots h) := mem_powersetCard.mpr
    ⟨(erase_subset x Y).trans hs,by rw [card_erase_of_mem hx,hc]⟩
  refine (mem_biUnion.mpr ⟨_,ha,mem_biUnion.mpr ⟨f,mem_univ _,?_⟩⟩)
  rw [Quartic.extend,ite_eq_left (And.intro hl ht)]
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hs hx,hf⟩,insert_erase hx⟩

def labels (U : Finset (Finset ℂ)) := (U.filter Clear).image key

theorem labels_size (hh : 0<h) (hv : Even h) (hs : ∀ Y ∈ U, Y ⊆ roots h ∧ Y.card=3) :
    U.card ≤ (labels U).card + h.choose 2 * fee h := by
  have hi : Set.InjOn key ↑(U.filter Clear) := by
    intro X hx Y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have a : TripleSet h Y := ⟨hh,hv,(hs _ hy).1,hy'⟩
    exact a.unique ⟨hh,hv,(hs _ hx).1,hx'⟩ he
  have hu : U ⊆ U.filter Clear ∪ failed h := by
    intro Y hy
    by_cases h : Clear Y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (loss (hs _ hy).1 (hs _ hy).2 h)
  rw [labels,card_image_of_injOn hi]
  exact ((card_le_card hu).trans (card_union_le ..)).trans (Nat.add_le_add_left (failed_size hh) _)

theorem from_label (hh : 0<h) (hv : Even h) (hs : ∀ Y ∈ U, Y ⊆ roots h ∧ Y.card=3)
    (hp : p ∈ labels U) : ∃ Y ∈ U, TripleSet h Y ∧ p=key Y := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact ⟨Y,hy,⟨hh,hv,(hs _ hy).1,hy'⟩,rfl⟩

theorem lift_to_set (hh : 40<h) (hv : Even h) (hs : ∀ Y ∈ U, Y ⊆ roots h ∧ Y.card=3)
    {M : Set (Set (Finset ℂ))} (hf : M.Finite)
    (hm : ∀ Y ∈ U, TripleSet h Y → seat h (key Y) ∈ M) :
    U.card ≤ 2*M.ncard + h.choose 2 * fee h := by
  have hi {p} (hp : p ∈ labels U) := from_label (by omega : 0<h) hv hs hp
  have ht : (↑((labels U).image (seat h)) : Set (Set (Finset ℂ))) ⊆ M := by
    intro D hD
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hD
    obtain ⟨Y,hy,Q,rfl⟩ := hi hp
    exact hm Y hy Q
  have h₁ := Set.ncard_le_ncard ht hf
  rw [Set.ncard_coe_finset] at h₁
  have h₂ : (labels U).card ≤ 2*((labels U).image (seat h)).card := by
    apply card_le_mul_card_image_of_maps_to (fun q (hq : q ∈ labels U) =>
      show seat h q ∈ (labels U).image (seat h) from mem_image_of_mem _ hq)
    intro D hD
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hD
    obtain ⟨Y,_,Q,rfl⟩ := hi hq
    obtain ⟨hn,hs,_,hc,_⟩ := Q.model_one hh
    refine le_trans (card_le_card ?_) (card_le_two (a:=key Y) (b:=conj (key Y)))
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨X,_,F,rfl⟩ := hi hp
    obtain ⟨hv,ht,ho,hv',_⟩ := F.model_one hh
    rw [mem_insert,mem_singleton,←hc,←hv']
    exact same_seat (h:=h) (by omega) hv hn ht hs ho (by rwa [hv',hc])
  have := labels_size (by omega) hv hs
  omega

end Four

end Trine

end Trace

end Directions
