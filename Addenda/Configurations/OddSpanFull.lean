module

public import Addenda.Configurations.OddSpanMark

/-!
# A full product set forces the edge ratio to generate all roots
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

variable (o : Mark A g c q m N)
include o

theorem Mark.all (h : m=N) : products A=roots N := by
  have hp := o.least.1
  exact eq_of_subset_of_card_le (Rim.product_in hp (o.rows.in_host o.least.fits hp))
    (by rw [card_roots hp,o.count,h])

theorem Mark.generator (h : m=N) : IsPrimitiveRoot g N := by
  have hr := o.all h
  have hp := o.least.1
  have hg := o.rows.in_host o.least.fits hp o.rows.base_mem
  have hq := o.rows.short
  let s := c*g^(q-1)
  have hs : s∈roots N := by rw [←hr];exact o.rows.mixed (mem_tile.mpr ⟨_,by omega,rfl⟩)
  have ht : c*g^q=s*g := by dsimp [s];rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega)]
  apply IsPrimitiveRoot.mk_of_lt _ hp ((mem_roots hp).mp hg)
  intro i hi hl he
  let T := (roots N).filter fun z => z^i≠s^i
  have hn : T.Nonempty := by
    have hb := base_prim hp
    refine ⟨s*Margin.base N,mem_filter.mpr ⟨mul_mem_roots hp hs ((mem_roots hp).mpr hb.pow_eq_one),?_⟩⟩
    intro ha
    rw [mul_pow] at ha
    have hz := unit_ne (roots_unit hp hs)
    have hh : Margin.base N^i=1 := mul_left_cancel₀ (pow_ne_zero _ hz) (by rw [ha,mul_one])
    exact hl.not_ge (Nat.le_of_dvd hi (hb.dvd_of_pow_eq_one _ hh))
  apply o.rows.barrier T (by rw [hr];exact filter_subset ..) hn
    (fun hv => (mem_filter.mp hv).2 rfl)
    (fun hv => (mem_filter.mp hv).2 (by rw [ht,mul_pow,he,mul_one]))
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mul_mem_roots hp hg hx,by rwa [mul_pow,he,one_mul]⟩

theorem Mark.spacing (h : m=N) :
    ∃ i, 2*q≤ i ∧ i+2*q≤N+1 ∧ c=g^i := by
  have hp := o.least.1
  have hh := o.generator h
  have : NeZero N := ⟨hp.ne'⟩
  obtain ⟨i,hi,he⟩ := hh.eq_pow_of_pow_eq_one
    ((mem_roots hp).mp (o.rows.in_host o.least.fits hp o.rows.offset))
  have hv : 2*q≤ i := by_contra fun e => o.no_short (by omega) he.symm
  refine ⟨i,hv,?_,he.symm⟩
  by_contra! e
  apply o.no_inverse (show N+1-i<2*q by omega)
  apply mul_left_cancel₀ o.rows.cnz
  rw [mul_inv_cancel_left₀ o.rows.cnz,←he,←pow_add,Nat.add_sub_of_le (by omega),
    pow_succ,hh.pow_eq_one,one_mul]

theorem Mark.separate : Disjoint (innerRun g 1 (q+1)) (innerRun g c q) ↔ m+4=6*q := by
  have hq := o.rows.short
  have ha : (innerRun g 1 (q+1)).card=2*(q+1)-3 :=
    tile_size o.length o.rows.nz (by simpa using o.rows.nz) (by omega)
  have hb : (innerRun g c q).card=2*q-3 :=
    tile_size o.length o.rows.nz (mul_ne_zero (pow_ne_zero _ o.rows.cnz) o.rows.nz) (by omega)
  have h := o.end_count
  unfold DoubleArc.ends at h
  have hh := card_union_add_card_inter (innerRun g 1 (q+1)) (innerRun g c q)
  rw [disjoint_iff_inter_eq_empty,←card_eq_zero];omega

theorem Mark.unfilled (h : m=N) (ht : m+4=6*q) : False := by
  obtain ⟨i,hi,hl,hc⟩ := o.spacing h
  have hg := o.generator h
  have hq := o.rows.short
  have hx : ∃ j k, 1≤j ∧ j≤2*(q+1)-3 ∧ 1≤k ∧ k≤2*q-3 ∧ 2*i+k=N+j := by
    by_cases hb : N≤2*i
    · exact ⟨2*i+1-N,1,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨1,N+1-2*i,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨j,k,hj,hu,hk,hv,hh⟩ := hx
  apply disjoint_left.mp (o.separate.mpr ht) (mem_first.mpr ⟨j,hj,hu,rfl⟩)
  exact mem_innerRun.mpr ⟨k,hk,hv,by rw [hc,←pow_mul,mul_comm i,←pow_add,hh,
    pow_add,hg.pow_eq_one,one_mul]⟩

theorem Mark.strict : m<N := by
  have hh := o.least.fits.count o.least.1
  rw [card_lines,←prod_card,o.count] at hh
  exact lt_of_le_of_ne hh fun he => o.unfilled he (o.rule.resolve_left (by omega))

end Turn.Span

end Directions
