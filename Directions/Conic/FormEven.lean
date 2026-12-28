module

public import Directions.Conic.FormPair

/-!
# Polygon orders and direction counts for antipodal pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem paired_order (hn : 5≤P.card) (hu : ‖g‖=1)
    (ha : P.image F=twinSet g (-1) ((P.card+1)/2) (P.card/2)) (hm : 0<m) :
    FitsOrder P m ↔ ∃ j, m=2*j ∧ (g^2)^j=1 := by
  constructor
  · intro h
    have h' : UnitSet (P.image F) := by rw [ha];exact paired_unit hu
    have ho : 1∈P.image F := by
      rw [ha];exact mem_twinSet.mpr (.inl ⟨0,by omega,pow_zero _⟩)
    have hg : g∈P.image F := by
      rw [ha];exact mem_twinSet.mpr (.inl ⟨1,by omega,pow_one _⟩)
    have hv : -1∈P.image F := by
      rw [ha];exact mem_twinSet.mpr (.inr ⟨0,by omega,by simp⟩)
    have he := (mem_roots hm).mp (h.normal hm hn h' ho hv)
    have hs := (mem_roots hm).mp (h.normal hm hn h' ho hg)
    have h₂ : Even m := by
      by_contra hh
      rw [(Nat.not_even_iff_odd.mp hh).neg_one_pow] at he
      norm_num at he
    obtain ⟨k,hk⟩ := h₂
    exact ⟨k,by omega,by rw [←pow_mul,show 2*k=m by omega,hs]⟩
  rintro ⟨j,rfl,hg⟩
  exact ⟨F,by rw [ha];exact twin_root (by omega) hg⟩

theorem Paired.data (hs : Paired P) (hn : 5≤P.card) :
    (lines P).card+4=2*P.card+P.card%2 ∧
      ∀ m, 0<m → FitsOrder P m → Even m ∧ 2*P.card≤m+2 := by
  obtain ⟨F,g,hu,hd,ha⟩ := hs
  constructor
  · have hd' : Distinct (g^2) ((P.card+1)/2+P.card/2-1) := by
      rw [show (P.card+1)/2+P.card/2=P.card by omega];exact hd
    rw [card_lines,←card_codes_affine F,←prod_card,ha,paired_count hu hd' (by omega) (by omega) (by omega)]
    omega
  intro m hm h
  obtain ⟨j,rfl,he⟩ := (paired_order hn hu ha hm).mp h
  refine ⟨⟨j,by omega⟩,?_⟩
  by_contra! hx
  exact hd j (by omega) (by omega) he

end Turn.Shapes

end Directions
