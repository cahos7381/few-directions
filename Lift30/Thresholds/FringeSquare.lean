/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FringeBalance

/-!
# Saturation of the ordinary square and the single critical end
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem products_sub_square (hu : UnitSet P) : products P ⊆ P*P := by
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
  exact mul_mem_mul hx hy

theorem saturation (hu : UnitSet P) (hp : (products P).card+5≤2*P.card) :
    P*P=products P := by
  rw [prod_card] at hp
  exact (eq_of_subset_of_card_le (products_sub_square hu)
    (by rw [prod_card,codes_eq_square hu hp])).symm

theorem Fringe.saturated (o : Fringe P a g h k)
    (ha : (products (tip P a h)).card+5≤2*(tip P a h).card)
    (hb : (products (tip P (a*g^(k+1)) h)).card+5≤2*(tip P (a*g^(k+1)) h).card) :
    P*P=products P := by
  refine Subset.antisymm ?_ (products_sub_square o.unit)
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  by_cases hxy : x=y
  · subst y
    obtain ⟨i,hi,ht⟩ := mem_stack.mp (o.sub hx)
    by_cases he : i=0
    · rw [he,pow_zero,mul_one] at ht
      have hl : x∈tip P a h := mem_inter.mpr ⟨hx,ht⟩
      have hp := mul_mem_mul hl hl
      rw [saturation (tip_set o.unit) ha] at hp
      exact image_mono _ (codes_mono tip_sub) hp
    by_cases hf : i=k+1
    · rw [hf] at ht
      have hl : x∈tip P (a*g^(k+1)) h := mem_inter.mpr ⟨hx,ht⟩
      have hp := mul_mem_mul hl hl
      rw [saturation (tip_set o.unit) hb] at hp
      exact image_mono _ (codes_mono tip_sub) hp
    exact o.centre_labels ((mid_mem o.frame).mpr ⟨i+i,by omega,by omega,
      layer_mul_mem o.frame.pos (unit_ne o.frame.anchor) (unit_ne o.frame.step) ht ht⟩)
  exact included o.unit hx hy hxy

theorem critical_end (hh : 5≤h) (hb : Stats h n m) (hl : 3≤n → n≤m)
    (ht : h+i+m+2*d+3=2*j+2*n) (hs : 2*j ≤ i+4) : n=h ∧ d=0 ∧ i+3=2*j := by
  obtain ⟨_,_,_,_,_⟩ := hb
  omega

/-- All $k+1$ layers away from the initial one are full. -/
structure CriticalEnd (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop extends Border P a g h k where
  last_full : (tip P (a*g^(k+1)) h).card=h
  critical : (products (tip P a h)).card+3=2*(tip P a h).card

theorem CriticalEnd.count (o : CriticalEnd P a g h k) (hh : 5≤h) :
    (codes P).card+3=2*P.card := by
  have ht := (from_tip (o.frame.coord_unit _) o.frame.pos o.last).dense
    (by rw [o.last_full];omega)
  rw [o.test,ht,o.last_full]
  have := o.critical
  omega

theorem Fringe.split (o : Fringe P a g h k) (hk : 2≤k) (hh : 5≤h)
    (he : (codes P).card+3=2*P.card) :
    ((products (tip P a h)).card+5≤2*(tip P a h).card ∧
      (products (tip P (a*g^(k+1)) h)).card+5≤2*(tip P (a*g^(k+1)) h).card) ∨
    CriticalEnd P a g h k ∨ CriticalEnd P (a*g^(k+1)) g⁻¹ h k := by
  have hv := o.balance.mp he
  by_cases ha : (products (tip P a h)).card+5≤2*(tip P a h).card
  · by_cases hb : (products (tip P (a*g^(k+1)) h)).card+5≤2*(tip P (a*g^(k+1)) h).card
    · exact .inl ⟨ha,hb⟩
    obtain ⟨hc,h₀,h₁⟩ := critical_end (i:=(products (tip P (a*g^(k+1)) h)).card)
      (d:=inside P a g h k) (j:=(tip P (a*g^(k+1)) h).card) hh
      (from_tip o.frame.anchor o.frame.pos o.first).toStats
      (products_lower (tip_set o.unit)) (by omega) (by omega)
    refine .inr (.inr ⟨(o.border hk h₀).reverse,?_,h₁⟩)
    rw [reverse_power (unit_ne o.frame.step) le_rfl,Nat.sub_self,pow_zero,mul_one,hc]
  obtain ⟨hc,h₀,h₁⟩ := critical_end hh
    (from_tip (o.frame.coord_unit _) o.frame.pos o.last).toStats
    (products_lower (tip_set o.unit)) hv (by omega)
  exact .inr (.inl ⟨o.border hk h₀,hc,h₁⟩)

end Directions.BandGap.Lift.Drop.Gram.Three
