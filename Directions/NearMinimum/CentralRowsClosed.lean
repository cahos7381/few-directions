module

public import Directions.NearMinimum.CentralRowsCost

/-!
# Closing the last exceptional orbit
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

def closedLimit (Q D : ℕ) := max (rowLimit Q D Q D) (8+6*D+Q*ceilingLoss D)

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem closed (hD : 0<D) (hn : closedLimit Q D < P.card)
    (hr : (D-1)*P.card ≤ I.card) : X=P := by
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hn
  apply eq_of_subset_of_card_le a₀.sub
  by_contra! hx
  have hi : 1*P.card ≤ Q*I.card := by
    rw [one_mul]
    exact a₀.many.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset ..)))
  have h₁ : 0<I.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) hi)
  have hh := a₀.price (d:=Q) (l:=D-1) (by rwa [show D-1+1=D by omega]) hD hx hi hr h₁
  rw [show D-1+1=D by omega,one_mul] at hh
  have he (x) (hp : x ∈ P) : x=0 ∨ x ∈ X := by
    by_contra! h
    have ht : symmetry x ∈ outside P X :=
      mem_image_of_mem symmetry (mem_erase.mpr ⟨h.1,mem_sdiff.mpr ⟨hp,h.2⟩⟩)
    have := card_pos.mpr (show (outside P X).Nonempty from ⟨_,ht⟩)
    omega
  obtain ⟨x,hp,hx⟩ := exists_mem_notMem_of_card_lt_card hx
  have h₀ := (he x hp).resolve_right hx
  have f₀ : Focus P X I T D Q := ⟨a₀,h₀ ▸ hp,h₀ ▸ hx,he⟩
  exact f₀.center_excluded hD hs hr

end Stage

def closureBound (d D : ℕ) :=
  max (threshold d D 0) (closedLimit (ratio d D) D)

namespace Config
variable (cfg : Config P I T)
include cfg

theorem all_conic (hD : 0<D) (hd : 0<d) (ha : P.card ≤ d*I.card)
    (hr : (D-1)*P.card ≤ I.card) (hc : (data P I T).card ≤ D*P.card)
    (hn : closureBound d D < P.card) : OnConic P := by
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hn
  obtain ⟨F,X,a₀,_⟩ := cfg.normal hD (by decide : 0<1) hd
    (s:=0) (by simpa using ha) hc hn
  have he := a₀.closed hD (by rwa [card_image_of_injective _ F.injective])
    (by rwa [card_image_of_injective _ F.injective])
  have hu := a₀.full.conic.image_affine F.symm
  rwa [he,image_affine_symm] at hu

end Config

end CompleteViews

end Directions
