module

public import Lift30.Background.Structure.BorderPathReverse

/-!
# Polygon orders of the two equality configurations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
theorem punctured_unit (hw : ‖w‖=1) : UnitSet (punctured w q) := by
  intro x hx
  obtain ⟨i,-,-,rfl⟩ := punctured_mem.mp hx
  rw [norm_pow,hw,one_pow]

theorem staggered_unit (hg : ‖g‖=1) : UnitSet (staggered g q) := by
  intro x hx
  rcases mem_twinSet.mp hx with ⟨j,-,rfl⟩|⟨j,-,rfl⟩ <;>
    simp [norm_pow,hg]

theorem punctured_order (hn : 5≤P.card) (hq : 1≤q) (hw : ‖w‖=1)
    (ha : P.image F=punctured w q) (hm : 0<m) : FitsOrder P m ↔ w^m=1 := by
  constructor
  · intro h
    have h' : UnitSet (P.image F) := by rw [ha];exact punctured_unit hw
    have ho : 1∈P.image F := by rw [ha];exact punctured_mem.mpr ⟨0,by omega,by decide,pow_zero _⟩
    have ht (i : ℕ) (hi : i≤2*q+1) (he : i≠1) : (w^i)^m=1 :=
      (mem_roots hm).mp (h.normal hm hn h' ho (by rw [ha];exact punctured_mem.mpr ⟨_,hi,he,rfl⟩))
    have hh := ht 3 (by omega) (by decide)
    rwa [show 3=2+1 by decide,pow_succ,mul_pow,ht 2 (by omega) (by decide),one_mul] at hh
  intro h
  refine ⟨F,?_⟩
  rw [ha]
  intro x hx
  obtain ⟨i,-,-,rfl⟩ := punctured_mem.mp hx
  exact power_root hm h _

theorem staggered_order (hn : 5≤P.card) (hq : 2≤q) (hg : ‖g‖=1)
    (ha : P.image F=staggered g q) (hm : 0<m) :
    FitsOrder P m ↔ ∃ j, m=2*j ∧ (g^2)^j=1 := by
  constructor
  · intro h
    have h' : UnitSet (P.image F) := by rw [ha];exact staggered_unit hg
    have ho : 1∈P.image F := by rw [ha];exact mem_twinSet.mpr (.inl ⟨0,by omega,pow_zero _⟩)
    have hh : g∈P.image F := by rw [ha];exact mem_twinSet.mpr (.inl ⟨1,by omega,pow_one _⟩)
    have hv : -g∈P.image F := by rw [ha];exact mem_twinSet.mpr (.inr ⟨0,by omega,by simp⟩)
    have he := (mem_roots hm).mp (h.normal hm hn h' ho hv)
    have hs := (mem_roots hm).mp (h.normal hm hn h' ho hh)
    have h₂ : Even m := by
      by_contra hh
      rw [(Nat.not_even_iff_odd.mp hh).neg_pow,hs] at he
      norm_num at he
    obtain ⟨k,hk⟩ := h₂
    exact ⟨k,by omega,by rw [←pow_mul,show 2*k=m by omega,hs]⟩
  rintro ⟨j,rfl,hh⟩
  have he : g^(2*j)=1 := by rw [pow_mul,hh]
  have hf : -g∈roots (2*j) := by
    rw [mem_roots hm,pow_mul,neg_sq,hh]
  refine ⟨F,?_⟩
  rw [ha]
  intro x hx
  rcases mem_twinSet.mp hx with ⟨i,-,rfl⟩|⟨i,-,rfl⟩
  · exact power_root hm he _
  exact mul_mem_roots hm hf (power_root hm he _)

theorem no_small (hm : (lines P).card+2=2*P.card) (hf : ¬FitsOrder P (lines P).card)
    (hj : 0<j) (he : j+2≤2*P.card) : ¬FitsOrder P j := by
  intro h
  have := h.count hj
  exact hf (by rwa [show (lines P).card=j by omega])

end Turn.Margin

end Directions
