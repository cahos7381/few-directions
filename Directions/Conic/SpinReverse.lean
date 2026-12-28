module

public import Directions.Conic.SpinMiss

/-!
# Reversing the orientation and bounding a hole in a complete pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem Track.reverse (h : Track A s t) : Track A t s := by
  constructor
  · intro v hv
    rw [←inv_div t s,div_inv_eq_mul,mul_comm]
    exact h.forward hv
  intro v hst hv
  have hx : v⁻¹∈A/A := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
    rw [inv_div]
    exact div_mem_div hy hx
  simpa only [div_inv_eq_mul,←div_eq_mul_inv,or_comm] using h.side hst.symm hx

theorem Drift.reverse (h : Drift A s t) : Drift A t s := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun v => f v⁻¹,?_⟩
  intro v hv h₁ h₂
  have hx : v⁻¹∈A/A := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
    rw [inv_div]
    exact div_mem_div hy hx
  rw [←inv_div t s] at h₂ ⊢
  have hc := hf _ hx (by simpa) (fun he => h₂ (inv_injective he))
  dsimp only
  rw [div_inv_eq_mul,mul_inv_rev,mul_comm,←div_eq_mul_inv]
  exact hc

theorem Unbalanced.rims (h : Unbalanced A s t) (hd : t/s*(t/s)≠1)
    (hm : (missing A).Nonempty) : rim A s t ∪ rim A t s=owners A := by
  symm
  apply eq_of_subset_of_card_le (owner_ends hd)
  have hs : rim A s t=defect A s := by simp [rim,card_eq_zero.mp h.snd]
  have hb : (rim A t s).card≤2 := by
    rw [rim,card_eq_zero.mp h.snd,empty_union]
    exact le_trans (card_le_card_of_injOn (fun x => t/x) (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ he => div_right_injective he)) h.fst
  rw [hs]
  exact (card_union_le ..).trans ((Nat.add_le_add h.fst hb).trans (h.base.four hm))

end Turn

end Directions
