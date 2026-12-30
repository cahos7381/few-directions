module

public import Addenda.Configurations.OddSpanOrient

/-!
# Overlapping middle intervals force odd counts or saturated hosts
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

structure Mark (A : Finset ℂ) (g c : ℂ) (q m N : ℕ) : Prop where
  rows : Duo A g c (q+1) q
  count : (products A).card=m
  least : ExactOrder A N
  even : Even m
  rule : m<N ∨ m+4=6*q

variable (o : Mark A g c q m N)
include o

theorem Mark.reorient : ∃ L : PlaneMap, Mark (A.image L) g (c⁻¹*g) q m N := by
  obtain ⟨L,hL⟩ := orient o.rows
  exact ⟨L,hL,by rw [prod_card,card_codes_affine,←prod_card,o.count],
    exact_image o.least L,o.even,o.rule⟩

theorem Mark.primitive (hc : c=g^j) : IsPrimitiveRoot g N := by
  have ho := o.least
  have hz := o.rows.in_host ho.fits ho.1
  apply IsPrimitiveRoot.mk_of_lt _ ho.1 ((mem_roots ho.1).mp (hz o.rows.base_mem))
  intro i hi hl h'
  apply hl.not_ge
  apply ho.min hi
  refine ⟨AffineEquiv.refl _ _,?_⟩
  rw [show A.image (AffineEquiv.refl ℝ ℂ)=A from image_id,o.rows.runs,hc]
  intro z hz'
  rcases mem_twinSet.mp hz' with ⟨a,-,rfl⟩|⟨a,-,rfl⟩
  · exact power_root hi h' _
  rw [←pow_add]
  exact power_root hi h' _

theorem Mark.no_short (hj : j<2*q) (hc : c=g^j) : False := by
  have hq := o.rows.short
  have hl : q+1≤j := by
    by_contra! h
    exact o.rows.apart h (j:=0) (by omega) (by rw [hc,pow_zero,mul_one])
  have h₀ : c=g^(q+1+(j-(q+1))) := by rw [Nat.add_sub_of_le hl,hc]
  have h := o.count
  rw [o.rows.labels,h₀,short_band _ (by omega) (by omega),
    capped_size o.least.1 (o.primitive hc)] at h
  have hv := o.rule
  have he := Nat.even_iff.mp o.even
  omega

theorem Mark.no_inverse (hj : j<2*q) (hc : c⁻¹*g=g^j) : False := by
  obtain ⟨L,hL⟩ := o.reorient
  exact hL.no_short hj hc

theorem Mark.no_prod (hi : i<2*q) (hj : j+1<2*q+i) (h : c*g^j=g^i) : False := by
  rcases le_total j i with hl|hl
  · apply o.no_short (show i-j<2*q by omega)
    apply mul_right_cancel₀ (pow_ne_zero j o.rows.nz)
    rw [h,←pow_add,Nat.sub_add_cancel hl]
  apply o.no_inverse (show j-i+1<2*q by omega)
  apply mul_left_cancel₀ o.rows.cnz
  apply mul_right_cancel₀ (pow_ne_zero i o.rows.nz)
  rw [mul_inv_cancel_left₀ o.rows.cnz,mul_assoc,←pow_add,show j-i+1+i=j+1 by omega,
    pow_succ,←mul_assoc,h,mul_comm]

theorem Mark.split : Split g c (q+1) q := by
  have hq := o.rows.short
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨j,hj,rfl⟩ := mem_tile.mp hz
  rcases mem_union.mp hz' with h|h
  · obtain ⟨i,hi,hl,h⟩ := mem_first.mp h
    exact o.no_prod (by omega) (by omega) h.symm
  obtain ⟨i,hi,hl,h⟩ := mem_innerRun.mp h
  rw [sq,mul_assoc] at h
  exact o.no_prod (by omega) (by omega) (mul_left_cancel₀ o.rows.cnz h)

theorem Mark.outside : Disjoint (DoubleArc.ends g c (q+1) q) (Shapes.tile g c (q+1+q-1)) :=
  o.split.symm

theorem Mark.stop (hl : 0<l) (hs : Shapes.tile g g l⊆DoubleArc.ends g c (q+1) q) :
    Distinct g (l+1) := by
  have hq := o.rows.short
  have ha : DoubleArc.ends g c (q+1) q⊆products A := by rw [o.rows.labels,regroup];exact subset_union_left ..
  intro k hk ht he
  apply o.rows.barrier _ (hs.trans ha) ⟨_,mem_tile.mpr ⟨0,hl,rfl⟩⟩
    (fun h => disjoint_left.mp o.outside (hs h) (mem_tile.mpr ⟨_,by omega,rfl⟩))
    (fun h => disjoint_left.mp o.outside (hs h) (mem_tile.mpr ⟨_,by omega,rfl⟩))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hz
  rw [←pow_succ']
  by_cases hb : i+1<l
  · exact mem_tile.mpr ⟨_,hb,rfl⟩
  refine mem_tile.mpr ⟨i+1-k,by omega,?_⟩
  rw [show g^(i+1-k)=g^(i+1) from by
    calc
      _ = g^(i+1-k)*g^k := by rw [he,mul_one]
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]]

theorem Mark.length : Distinct g (2*q) := by
  have hq := o.rows.short
  have ha : Shapes.tile g g (2*q-1)⊆DoubleArc.ends g c (q+1) q := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
    exact mem_union_left _ (mem_first.mpr ⟨i+1,by omega,by omega,pow_succ' ..⟩)
  have := o.stop (by omega) ha
  rwa [show 2*q-1+1=2*q by omega] at this

theorem Mark.end_count : (DoubleArc.ends g c (q+1) q).card+2*q=m := by
  have hq := o.rows.short
  have hc := o.count
  rwa [o.rows.labels,regroup,card_union_of_disjoint o.outside,
    tile_size o.length o.rows.nz o.rows.cnz (by omega),show q+1+q-1=2*q by omega] at hc

end Turn.Span

end Directions
