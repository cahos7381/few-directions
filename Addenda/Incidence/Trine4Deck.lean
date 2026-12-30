module

public import Addenda.Incidence.Trine4Parity

/-!
# Number of triples with a prescribed square count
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

def hands (k m : ℕ) := powersetCard m (roots k) ×ˢ powersetCard (3-m) (roots (2*k) \ roots k)

def deck (k m : ℕ) := (hands k m).image fun s => s.1 ∪ s.2

variable {B' : Finset ℂ × Finset ℂ}

theorem hand (hs : B' ∈ hands k m) :
    (B'.1 ∪ B'.2) ∩ roots k = B'.1 ∧ (B'.1 ∪ B'.2) \ roots k = B'.2 ∧
    Disjoint B'.1 B'.2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hs
  have h₁ := (mem_powersetCard.mp ha).1
  have h₂ := (mem_powersetCard.mp hb).1
  have hd := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (h₂ hy)).2 (h₁ hx))
  refine ⟨?_,?_,hd⟩
  · ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,hx⟩ => h.resolve_right (fun hb => (mem_sdiff.mp (h₂ hb)).2 hx),
      fun h => ⟨Or.inl h,h₁ h⟩⟩
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun ⟨h,hx⟩ => h.resolve_left (fun ha => hx (h₁ ha)),
    fun h => ⟨Or.inr h,(mem_sdiff.mp (h₂ h)).2⟩⟩

theorem square_sub (hk : 0<k) : roots k ⊆ roots (2*k) :=
  fun _ hx => root_lift (by omega) hk (dvd_mul_left k 2) hx

theorem deck_size (hk : 0<k) (m : ℕ) :
    (deck k m).card = k.choose m * k.choose (3-m) := by
  have hi : Set.InjOn (fun s : Finset ℂ × Finset ℂ => s.1 ∪ s.2) ↑(hands k m) := by
    intro u hu v hv he
    dsimp only at he
    exact Prod.ext ((hand hu).1.symm.trans ((congrArg (· ∩ roots k) he).trans (hand hv).1))
      ((hand hu).2.1.symm.trans ((congrArg (· \ roots k) he).trans (hand hv).2.1))
  rw [deck,card_image_of_injOn hi,hands,card_product,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (square_sub hk),card_roots hk,card_roots (by omega : 0<2*k),
    show 2*k-k=k by omega]

theorem deal (hk : 0<k) (hm : m≤3) (hy : Y ∈ deck k m) :
    Y ⊆ roots (2*k) ∧ Y.card=3 ∧ (Y ∩ roots k).card=m := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  obtain ⟨hh,_,hd⟩ := hand hs
  obtain ⟨ha,hb⟩ := mem_product.mp hs
  obtain ⟨ha,h₁⟩ := mem_powersetCard.mp ha
  obtain ⟨hb,h₂⟩ := mem_powersetCard.mp hb
  rw [card_union_of_disjoint hd,hh,h₁,h₂]
  exact ⟨union_subset (ha.trans (square_sub hk)) (hb.trans sdiff_subset),by omega,rfl⟩

end Four

end Trine

end Trace

end Directions
