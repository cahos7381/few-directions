module

public import Addenda.Incidence.TrineHalf

/-!
# An explicit bound for triples lost to short relations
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

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Quartic Spectrum Chord

def fee (h : ℕ) := 33^2 * (16*h.gcd conductor)

def failed (h : ℕ) := (powersetCard 2 (roots h)).biUnion fun A =>
  (univ : Finset (A → Fin 33)).biUnion (Quartic.extend h A)

def good (h : ℕ) := (viable h).filter Clear

theorem failed_size (hh : 0 < h) : (failed h).card ≤ h.choose 2 * fee h := by
  have hc : h.choose 2 = (powersetCard 2 (roots h)).card := by rw [card_powersetCard,card_roots hh]
  rw [hc]
  unfold failed
  apply card_biUnion_le_card_mul
  intro A ha
  have ht := card_biUnion_le_card_mul univ (Quartic.extend h A) _ (fun f _ => extend_bound hh f)
  rwa [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp ha).2] at ht


theorem lower (hh : 0 < h) : (viable h).card ≤ (good h).card + h.choose 2*fee h := by
  have hs : viable h ⊆ good h ∪ failed h := by
    intro Y hy
    by_cases he : Clear Y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,he⟩)
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
    obtain ⟨e,hb,hm,hp,x,hx,hn⟩ := positive hc he
    obtain ⟨f,hl,ht,hf⟩ := identify hb hm hp hx hn
    have ha : Y.erase x ∈ powersetCard 2 (roots h) := mem_powersetCard.mpr
      ⟨(erase_subset x Y).trans hs,by rw [card_erase_of_mem hx,hc]⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,ha,mem_biUnion.mpr ⟨f,mem_univ _,?_⟩⟩)
    rw [Quartic.extend,ite_eq_left (And.intro hl ht)]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hs hx,hf⟩,insert_erase hx⟩
  have ht := (card_le_card hs).trans (card_union_le ..)
  exact ht.trans (Nat.add_le_add_left (failed_size hh) _)


end Trine

end Trace

end Directions
