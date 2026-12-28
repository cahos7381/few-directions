module

public import Directions.Conic.SpinCrossing

/-!
# One missing partner on either side does not block the sweep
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

theorem SmallHoles.fixed (h : SmallHoles A s t) (hn : (pairsAt A v).card=2)
    (hx : u∈pairsAt A v) (hm : s*v∉restricted A) : u*u=s/v := by
  obtain ⟨ha,hb⟩ := h.both hn hx
  have hc := owners_sub (h.twin ha)
  have hd := owners_sub (h.twin hb)
  rcases unhurt h.fst (owners_sub ha) hc with he|he
  · exact fixed_pair hx hm (fun hu => (mem_filter.mp hu).2 he)
  have hk : -u∈pairsAt A v := mem_filter.mpr ⟨hc,by rwa [mul_neg]⟩
  have := fixed_pair hk hm (fun hu => (mem_filter.mp hu).2 he)
  rwa [neg_mul_neg] at this

theorem SmallHoles.track (h : SmallHoles A s t) : Track A s t := by
  refine ⟨fun hv => h.step hv,?_⟩
  intro v hst hv
  have h₀ := pairs_large hv
  have h₁ := h.size
  have h₂ := h.fst
  have h₃ := h.snd
  by_cases hn : (pairsAt A v).card=2
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pairsAt A v).card by omega)
    by_contra! hm
    have he := h.fixed hn hx hm.1
    have hy : v*x∈pairsAt A v⁻¹ :=
      mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [inv_mul_cancel_left];exact (mem_filter.mp hx).1⟩
    have hl := h.flip.fixed (by rw [←r_eq,Energy.r_inv,r_eq,hn]) hy
      (by rw [←div_eq_mul_inv];exact hm.2)
    rw [mul_mul_mul_comm,he,mul_assoc,mul_div_cancel,div_inv_eq_mul,mul_comm v] at hl
    exact hst (mul_right_cancel hl)
  exact side_of_many (by omega) hst

end Turn

end Directions
