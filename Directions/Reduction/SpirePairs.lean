module

public import Directions.Reduction.LancetSpecialize
public import Directions.Reduction.MaxVolRank

/-!
# Internal pairs which survive cancellation at a real direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spire

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P A : Finset ℂ} {x y t z : ℂ} {d : ℝ} {l k : ℕ} {σ ψ : ℂ → ℂ}

def mate (A : Finset ℂ) (d : ℝ) :=
  Wiring.next A (Grid.rank (slopeSet A) d)

def retained (A : Finset ℂ) (σ : ℂ → ℂ) (d : ℝ) :=
  A.filter fun x => x.re < (mate A d x).re ∧ σ x + σ (mate A d x) ≠ 0

def links (A : Finset ℂ) (σ : ℂ → ℂ) (d : ℝ) :=
  (A ×ˢ A).filter fun e => e.1.re < e.2.re ∧ slope e.1 e.2 = d ∧ σ e.1 + σ e.2 ≠ 0

theorem mates (ha : Regular A) (d : ℝ) (x : ℂ) :
    mate A d (mate A d x) = x :=
  ha.reverse _ _

theorem mate_mem (hx : x ∈ A) (d : ℝ) : mate A d x ∈ A :=
  next_mem hx _

theorem mate_slope (hd : d ∈ slopeSet A) (hne : x ≠ mate A d x) :
    slope x (mate A d x) = d := by
  have h : active A (Grid.rank (slopeSet A) d) x := by
    by_contra hn
    exact hne (by rw [mate,Wiring.next,dite_eq_right hn])
  exact Grid.rank_inj _ h.next.mem hd h.next.at_tick

theorem links_count (ha : Regular A) (hd : d ∈ slopeSet A) (σ : ℂ → ℂ) :
    (retained A σ d).card = (links A σ d).card := by
  apply card_bij (fun x _ => (x,mate A d x))
  · intro x hx
    obtain ⟨hx,hl,hs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mate_mem hx d⟩,hl,mate_slope hd ?_,hs⟩
    exact fun he => hl.ne (congrArg Complex.re he)
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  rintro ⟨x,y⟩ h
  obtain ⟨hxy,hl,ht,hs⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hm : mate A d x = y := by
    apply ha.edge_next
    refine ⟨hx,hy,fun he => hl.ne (congrArg Complex.re he),?_⟩
    rw [tick,ht]
  exact ⟨x,mem_filter.mpr ⟨hx,by simpa [hm] using And.intro hl hs⟩,by rw [hm]⟩

theorem idle_zero (ha : Regular A) (hd : d ∈ slopeSet A)
    (hx : x ∈ A) (h : mate A d x = x) : (Jet.weight A x).eval d = 0 := by
  rw [weight_root ha hx,Jet.holes,mem_sdiff]
  refine ⟨hd,?_⟩
  intro he
  obtain ⟨y,hy,ht⟩ := mem_image.mp he
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  refine hne (Eq.trans ?_ h)
  symm
  apply ha.edge_next
  exact ⟨hx,hy,hne.symm,by rw [tick,ht]⟩

end Spire

end Directions
