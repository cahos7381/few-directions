module

public import Addenda.Results.JamisonDualRow

/-!
# Changing the orientation of a pair of unequal arcs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem near_barrier (hu : UnitSet A) (hs : s∈products A) (ht : t∈products A)
    (ha : Near (products A) s t) (hg : t/s=g) : Barrier A g s t := by
  obtain ⟨w,d,a,F,o⟩ := cut_exists hu hs ht ha.1 ha.2
  have h := (barriers o.reg o.initial.1 o.initial.2 F.symm).1
  rw [image_affine_symm,jump,Units.val_div_eq_div_val,(o.forward o.fst).2,(o.forward o.snd).2,hg] at h
  exact h

theorem arc_unit (hg : ‖g‖=1) (hc : ‖c‖=1) (p q : ℕ) : UnitSet (twinSet g c p q) := by
  intro x hx
  rcases mem_twinSet.mp hx with ⟨i,-,rfl⟩|⟨i,-,rfl⟩ <;> simp [norm_pow,hg,hc]

theorem orient (o : Duo A g c (q+1) q) :
    ∃ (L : PlaneMap), Duo (A.image L) g (c⁻¹*g) (q+1) q := by
  let L := Symmetry.reflection (g^q)
  have hf : A.image L=twinSet g (c⁻¹*g) (q+1) q := by rw [o.runs];exact odd_flip o.gen o.other
  have hd : ‖c⁻¹*g‖=1 := by rw [norm_mul,norm_inv,o.gen,o.other,inv_one,one_mul]
  have hu : UnitSet (A.image L) := by rw [hf];exact arc_unit o.gen hd _ _
  have hq := o.short
  have hs : c*g^(q-1)∈products A := o.mixed (mem_tile.mpr ⟨_,by omega,rfl⟩)
  have ht : c*g^q∈products A := o.mixed (mem_tile.mpr ⟨_,by omega,rfl⟩)
  have hn := flip_close o.unit (pow_ne_zero q o.nz) rfl hu
    (o.near.reverse (prod_unit o.unit) hs ht)
  rw [flip_index o.gen o.other (by omega),flip_index o.gen o.other (by omega),
    show 2*q-q=q by omega,show 2*q-(q-1)=q+1 by omega] at hn
  have h₁ : c⁻¹*g*g^(q-1)=c⁻¹*g^q := by rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega)]
  have h₂ : c⁻¹*g*g^q=c⁻¹*g^(q+1) := by rw [mul_assoc,←pow_succ']
  refine ⟨L,o.len,hq,o.lower,o.upper,o.gen,hd,hf,by rw [card_image_of_injective _ L.injective,o.size],
    ?_,by rw [h₁,h₂];exact hn⟩
  have hl : (products (A.image L))=bands g (c⁻¹*g) (q+1) q := by
    have he : (twinSet g (c⁻¹*g) (q+1) q).card=q+1+q := by
      rw [←hf,card_image_of_injective _ L.injective,o.size]
    have hdis : apart g (c⁻¹*g) (q+1) q := by
      intro i hi j hj hh
      have hb := card_union_add_card_inter (arc g (q+1)) (Shapes.tile g (c⁻¹*g) q)
      change (arc g (q+1) ∪ Shapes.tile g (c⁻¹*g) q).card=_ at he
      have ht' := tile_size o.different o.nz (unit_ne hd) (by omega : q≤q+1)
      have hc := o.simple.1
      have hpos : 0<(arc g (q+1) ∩ Shapes.tile g (c⁻¹*g) q).card :=
        card_pos.mpr ⟨_,mem_inter.mpr ⟨mem_arc.mpr ⟨i,hi,hh⟩,mem_tile.mpr ⟨j,hj,rfl⟩⟩⟩
      omega
    rw [hf];exact twin_bands (arc_unit o.gen hd _ _) o.different o.nz (unit_ne hd)
      le_rfl (by omega) (by omega) hq hdis
  have hv (i : ℕ) (hi : i≤q) : c⁻¹*g*g^i∈products (A.image L) := by
    rw [hl]
    exact mem_union_left _ (mem_union_right _ (mem_tile.mpr ⟨_,by omega,rfl⟩))
  rw [←h₁,←h₂] at hn
  apply near_barrier hu (hv _ (by omega)) (hv _ le_rfl) hn
  rw [div_eq_iff (mul_ne_zero (unit_ne hd) (pow_ne_zero _ o.nz)),mul_left_comm,←pow_succ',
    Nat.sub_add_cancel (by omega)]

end Turn.Span

end Directions
