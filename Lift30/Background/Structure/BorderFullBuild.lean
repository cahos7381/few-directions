module

public import Lift30.Background.Structure.BorderFullGaps

/-!
# Constructing the first two directions from adjacent cross sums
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
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem Layout.order (o : Layout g p q r N) : ExactOrder (block g p q r) N := by
  have hv := o.long
  have hs := o.short
  have hf : FitsOrder (block g p q r) N := ⟨AffineEquiv.refl _ _,by rw [show
    (block g p q r).image (AffineEquiv.refl ℝ ℂ)=block g p q r from image_id];exact o.root⟩
  refine ⟨o.positive,fun j hj => ⟨?_,hf.more o.positive hj⟩⟩
  intro h
  have h₁ : 1∈block g p q r := mem_block.mpr (.inl ⟨0,by omega,pow_zero _⟩)
  have h₂ : g∈block g p q r := mem_block.mpr (.inl ⟨1,by omega,pow_one _⟩)
  have hid : (block g p q r).image (AffineEquiv.refl ℝ ℂ)=block g p q r := image_id
  have ht := h.normal hj (by rw [o.size];omega) (L:=AffineEquiv.refl ℝ ℂ)
    (by rw [hid];exact o.unit) (by rwa [hid])
  rw [hid] at ht
  exact o.prim.dvd_of_pow_eq_one _ ((mem_roots hj).mp (ht h₂))

theorem Layout.cross (o : Layout g p q r N) (hk : k=q-1 ∨ k=q) :
    g^(p+r)*g^k∈products (block g p q r) := by
  have := o.long
  have := o.short
  rw [o.labels,←pow_add]
  exact ⟨_,.inr (.inl ⟨by omega,by omega⟩),rfl⟩

theorem Layout.certificate (o : Layout g p q r N) (hb : g=base N) :
    Certificate (block g p q r) 2 := by
  have h₁ := o.cross (.inl rfl)
  have h₂ := o.cross (.inr rfl)
  have hz := o.prim.ne_zero o.positive.ne'
  have hp := o.long
  have hq := o.short
  have hl := o.lower
  have ht := o.upper
  have hu := o.space
  have he : g^(p+r)*g^(q-1)*base N=g^(p+r)*g^q := by
    rw [←hb,mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega)]
  apply cross_cut o.unit (by rw [o.size];omega) h₁ h₂
    (by rw [←he];exact base_close (by omega) (Rim.product_in o.positive o.root) h₁ (by rwa [he]))
  have hc (i j k l : ℕ) := cross_tally (i:=i) (j:=j) (k:=k) (l:=l) (A:=block g p q r)
    hz (pow_ne_zero (p+r) hz) (large_step o.prim le_rfl) (by omega : p≤N)
    (by omega : q≤N) rfl (fun _ hi _ hj => o.apart hi hj)
  have h₃ := hc 0 0 (q-1) q (by omega) (by omega) (by omega)
  have h₄ := hc 1 (q+1-p) q (p-1) (by omega) (by omega) (by omega)
  rw [o.size]
  omega

theorem Layout.realized (o : Layout g p q r N) (hb : g=base N)
    (hm : (products (block g p q r)).card=m) : Realized (p+q) m 2 N := by
  obtain ⟨F,hx,hv⟩ := (o.certificate hb).realize o.unit
  have hh := exact_image o.order F
  exact ⟨_,by rw [card_image_of_injective _ F.injective,o.size],
    hh.fits.ellipse hh.1,hx,by rw [card_lines_affine,card_lines,←prod_card,hm],hv,hh⟩

end Turn.Margin

end Directions
