module

public import Addenda.Configurations.PairRiseTwin

/-!
# All mixed pairings near the middle of the cross band
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


theorem center_cert (hu : UnitSet (twinSet g c p q)) (hd : Distinct g N)
    (hg : g≠0) (hc : c≠0) (hp : p≤N) (hq : q≤N)
    (h₁ : 2≤q) (h₂ : q≤p) (h₃ : p≤q+1) (hs : apart g c p q)
    (ha : Near (products (twinSet g c p q)) (c*g^(q-1)) (c*g^q)) :
    Certificate (twinSet g c p q) 2 := by
  have ht := twin_card hd hg hc hp hq hs
  apply cross_cut hu (by omega) _ _ ha
  · have h₄ := cross_tally (i:=0) (j:=0) (l:=q) (k:=q-1) hg hc hd hp hq rfl hs
      (by omega) (by omega) (by omega)
    have h₅ := cross_tally (i:=1) (j:=q+1-p) (l:=p-1) (k:=q) hg hc hd hp hq rfl hs
      (by omega) (by omega) (by omega)
    omega
  · rw [twin_bands hu hd hg hc hp hq (by omega) h₁ hs]
    exact mem_union_left _ (mem_union_right _ (mem_tile.mpr ⟨_,by omega,rfl⟩))
  rw [twin_bands hu hd hg hc hp hq (by omega) h₁ hs]
  exact mem_union_left _ (mem_union_right _ (mem_tile.mpr ⟨_,by omega,rfl⟩))

theorem center_realized (hN : 3≤N) (hp : p≤N) (hq : q≤N) (h₀ : 5≤p+q)
    (h₁ : 2≤q) (h₂ : q≤p) (h₃ : p≤q+1) (hc : c≠0)
    (hs : apart (Margin.base N) c p q)
    (ha : twinSet (Margin.base N) c p q⊆roots N)
    (hm : (bands (Margin.base N) c p q).card=m) : Realized (p+q) m 2 N := by
  have hh : 0<N := by omega
  have hg := base_prim hh
  have hz := hg.ne_zero hh.ne'
  have hd := large_step hg le_rfl
  have hu : UnitSet (twinSet (Margin.base N) c p q) := fun _ hx => roots_unit hh (ha hx)
  have he := twin_bands hu hd hz hc hp hq (by omega) h₁ hs
  have ht := twin_card hd hz hc hp hq hs
  have hn : Near (products (twinSet (Margin.base N) c p q))
      (c*Margin.base N^(q-1)) (c*Margin.base N^q) := by
    rw [show c*Margin.base N^q=c*Margin.base N^(q-1)*Margin.base N by
      rw [mul_assoc,←pow_succ,show q-1+1=q by omega]]
    apply base_close hN (Rim.product_in hh ha)
    · rw [he];exact mem_union_left _ (mem_union_right _ (mem_tile.mpr ⟨_,by omega,rfl⟩))
    rw [mul_assoc,←pow_succ,he]
    exact mem_union_left _ (mem_union_right _ (mem_tile.mpr ⟨_,by omega,rfl⟩))
  have hv := center_cert hu hd hz hc hp hq h₁ h₂ h₃ hs hn
  rw [←ht]
  apply normalized (by omega) hh ha _ hg _ (he ▸ hm) hv
  · exact mem_twinSet.mpr (.inl ⟨0,by omega,pow_zero _⟩)
  exact mem_twinSet.mpr (.inl ⟨1,by omega,pow_one _⟩)

end Turn.Rise

end Directions
