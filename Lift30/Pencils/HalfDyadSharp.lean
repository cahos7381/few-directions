/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadSpread
public import Lift30.Pencils.HalfSharp

/-!
# All dyadic maximizers and a four-point realization of order twelve
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {k : ℕ} {a d r s t w : ℂ} {P : Finset (ℂ × ℂ)}

theorem Angles.pairs (g : Angles k a d r s t) (hw : IsPrimitiveRoot w 3)
    {u : ℂ × ℂ} (hu : u∈panel a d r s t w) :
    u.1∈roots (3*2^(k+2)) ∧ u.2∈roots (3*2^(k+2)) := by
  obtain ⟨ha,hd,hr,hs,ht⟩ := g.signs
  have h₀ {x : ℂ} (hx : Sign (x^(2^(k+1)))) : x^(3*2^(k+2))=1 := by
    rw [mul_comm,pow_mul,pow_succ' (2:ℕ) (k+1),rooted hx,one_pow]
  have h₁ : w^(3*2^(k+2))=1 := by rw [pow_mul,hw.pow_eq_one,one_pow]
  simp only [panel,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl <;>
    simp only [mem_roots (show 0<3*2^(k+2) by positivity),mul_pow,h₀ (Or.inl hd),h₀ (Or.inl hr),
      h₀ (Or.inl ht),h₀ (Or.inr ha),h₀ (Or.inr hs),h₁,one_pow,one_mul,and_self]

theorem Angles.sample (g : Angles k a d r s t) (hw : IsPrimitiveRoot w 3)
    (hp : Mark a d r s t) :
    ∃ F : Form, Sample (panel a d r s t w) Prod.fst Prod.snd (3*2^(k+2)) F := by
  obtain ⟨F,hf,hm,he⟩ := g.interpolate hw hp
  refine ⟨F,?_,?_,fun _ h => (g.pairs hw h).1,fun _ h => (g.pairs hw h).2,hf,hm,he⟩
  · intro x hx y hy h
    exact Prod.ext h (hf.unique (he x hx) (by rw [h];exact he y hy))
  intro x hx y hy h
  exact Prod.ext (hf.inject (he x hx) (by rw [h];exact he y hy)) h

theorem Pattern.realize (hp : Pattern P) (hv : v 2<1) :
    P.card=4 ∧ Expands v P Prod.fst Prod.snd ∧
      ∃ (k : ℕ) (F : Form), Sample P Prod.fst Prod.snd (3*2^(k+2)) F := by
  obtain ⟨k,a,d,r,s,t,w,g,hw,hp,rfl⟩ := hp
  exact ⟨g.size,g.expands hv hw,k,g.sample hw hp⟩

theorem example_four (hv : v 2<1) (hw : IsPrimitiveRoot w 3) :
    let P := panel I (-1) 1 (-I) (-1) w
    P.card=4 ∧ Expands v P Prod.fst Prod.snd ∧
      ∃ F : Form, Sample P Prod.fst Prod.snd 12 F := by
  have g : Angles 0 I (-1) 1 (-I) (-1) := by
    constructor <;> norm_num [I_sq]
  have h : Mark I (-1) 1 (-I) (-1) := by
    have h₀ : tr I=0 := (tr_zero I_ne_zero).mpr I_sq
    refine Or.inl ⟨1,Or.inl rfl,by rw [tr_neg,h₀,neg_zero,mul_zero],Or.inl ?_⟩
    norm_num [tr,I_sq]
  exact ⟨g.size,g.expands hv hw,g.sample hw h⟩

theorem second_place : ∃ V : ValuationSubring ℂ,V.valuation 2<1 := by
  have h : ¬IsIntegral ℤ ((2:ℂ)⁻¹) := by
    intro hi
    have hh : IsIntegral ℤ ((1:ℚ)/2) := by
      rw [←isIntegral_ratCast_iff (K:=ℂ)]
      simpa using hi
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
    change (z:ℚ)=1/2 at hz
    have he : z*2=1 := by exact_mod_cast (eq_div_iff (by norm_num : (2:ℚ)≠0)).mp hz
    omega
  obtain ⟨V,hv⟩ := finite_place h
  rw [map_inv₀,one_lt_inv₀ (show 0<V.valuation 2 from pos_iff_ne_zero.mpr (by simp))] at hv
  exact ⟨V,hv⟩

theorem sharp : ∃ (V : ValuationSubring ℂ) (T : Finset (ℂ × ℂ)) (F : Form), V.valuation 2<1 ∧
    T.card=4 ∧ Sample T Prod.fst Prod.snd 12 F ∧ Expands V.valuation T Prod.fst Prod.snd := by
  obtain ⟨V,hv⟩ := second_place
  obtain ⟨hc,he,F,ha⟩ := example_four hv (Complex.isPrimitiveRoot_exp 3 (by decide))
  exact ⟨V,_,F,hv,hc,ha,he⟩


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
