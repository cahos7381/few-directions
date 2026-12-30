/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveTypes

/-!
# The possible positions of the two marked entries
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {m : ℕ} {x y z e f ω : ℂ} {U : Finset ℂ}

theorem packet_mem : z∈packet ω x ↔ z=x ∨ z=ω/x ∨ z=ω^2/x := by simp [packet]

namespace Matched
variable (d : Matched m U e f ω x y)
include d

theorem together (he : e=x) (hf : f=ω/x) : Typed m U (duo e f) := by
  have hh : e*f=ω := by rw [he,hf,mul_div_cancel₀ _ d.nx]
  have hp := d.prod
  rw [hh] at hp
  have hy : y=ω/x := by
    apply (eq_div_iff d.nx).mpr
    linear_combination ω*hp-x*y*d.cube.pow_eq_one
  exact d.type_one hy (by rw [he,hf,hy])

theorem inverses (he : e=ω/x) (hf : f=ω^2/x) : Typed m U (duo e f) := by
  have hh : e*f=1/x^2 := by
    rw [he,hf,div_mul_div_comm,show ω*ω^2=ω^3 by ring,d.cube.pow_eq_one,sq x]
  have hp := d.prod
  have hx := d.nx
  rw [hh] at hp
  field_simp at hp
  exact d.type_two hp (by rw [he,hf])

theorem same (he : e∈packet ω x) (hf : f∈packet ω x) : Typed m U (duo e f) := by
  have hn {a : ℂ} (he : e=a) (hf : f=a) : False := d.distinct (he.trans hf.symm)
  rcases packet_mem.mp he with h|h|h <;> rcases packet_mem.mp hf with k|k|k
  · exact (hn h k).elim
  · exact d.together h k
  · exact d.flip.together h k
  · rw [duo_swap];exact d.swap.together k h
  · exact (hn h k).elim
  · exact d.inverses h k
  · rw [duo_swap];exact d.swap.flip.together k h
  · rw [duo_swap];exact d.swap.inverses k h
  exact (hn h k).elim

theorem principal (he : e=x) (hf : f=y) : Typed m U (duo e f) := by
  have hp := d.prod
  rw [he,hf] at hp
  have h : (x*y)^3=1 := by linear_combination hp
  obtain ⟨i,hi,hv⟩ := d.cube.eq_pow_of_pow_eq_one h
  interval_cases i
  · rw [pow_zero] at hv
    exact (d.nonzero hv.symm).elim
  · rw [pow_one] at hv
    exact d.type_one ((eq_div_iff d.nx).mpr (by rw [mul_comm,hv])) (by rw [he,hf])
  exact d.flip.type_one ((eq_div_iff d.nx).mpr (by rw [mul_comm,hv])) (by rw [he,hf])

theorem inverse_both (he : e=ω/x) (hf : f=ω/y) : Typed m U (duo e f) := by
  have hp := d.prod
  have hx := d.nx
  have hy := d.ny
  rw [he,hf] at hp
  field_simp at hp
  have h : ω=x*y := by
    linear_combination hp-ω*d.cube.pow_eq_one
  have h₁ : y=ω/x := (eq_div_iff hx).mpr (by rw [mul_comm,h])
  have h₂ : x=ω/y := (eq_div_iff hy).mpr h.symm
  exact d.type_one h₁ (by rw [duo_swap,he,hf,←h₁,←h₂])

theorem inverse_opposite (he : e=ω/x) (hf : f=ω^2/y) : False := by
  have hp := d.prod
  have hx := d.nx
  have hy := d.ny
  rw [he,hf,div_mul_div_comm,show ω*ω^2=ω^3 by ring,d.cube.pow_eq_one] at hp
  field_simp at hp
  exact d.nonzero hp.symm

theorem mixed (he : e=x) (hf : f=ω/y) : Typed m U (duo e f) := by
  have hp := d.prod
  have hy := d.ny
  rw [he,hf] at hp
  field_simp at hp
  exact d.type_three (by linear_combination -hp) (by rw [he,hf])

theorem separated (he : e∈packet ω x) (hf : f∈packet ω y) : Typed m U (duo e f) := by
  rcases packet_mem.mp he with h|h|h <;> rcases packet_mem.mp hf with k|k|k
  · exact d.principal h k
  · exact d.mixed h k
  · exact d.flip.mixed h k
  · rw [duo_swap];exact d.swap.turn.mixed k h
  · exact d.inverse_both h k
  · exact (d.inverse_opposite h k).elim
  · rw [duo_swap];exact d.swap.turn.flip.mixed k h
  · exact (d.swap.turn.inverse_opposite k h).elim
  exact d.flip.inverse_both h k

theorem typed : Typed m U (duo e f) := by
  have he : e∈packet ω x+packet ω y := by rw [←d.eq,bundle_mem];simp
  have hf : f∈packet ω x+packet ω y := by rw [←d.eq,bundle_mem];simp
  rcases Multiset.mem_add.mp he with h|h <;> rcases Multiset.mem_add.mp hf with k|k
  · exact d.same h k
  · exact d.separated h k
  · exact d.turn.separated h k
  exact d.turn.same h k

end Matched

theorem Sextet.typed (d : Sextet m U e f) (hz : (bundle U e f).sum≠0)
    (hs : ∀ z∈bundle U e f, (bundle U e f).sum≠z-z⁻¹) : Typed m U (duo e f) := by
  obtain ⟨ω,hw⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_,Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  obtain ⟨hp,R,S,he,hR,hS⟩ := d.split hw
  have hh {A B : Multiset ℂ} (h : bundle U e f=A+B) (ha : A.sum=0) (hb : Kind m ω B) :
      False := by
    rcases hb with hb|⟨z,_,rfl⟩
    · exact hz (by rw [h,Multiset.sum_add,ha,hb,add_zero])
    exact hs z (by rw [h];exact Multiset.mem_add.mpr (Or.inr (packet_mem.mpr (Or.inl rfl))))
      (by rw [h,Multiset.sum_add,ha,zero_add,packet_sum hw])
  have hR' := hR.resolve_left (fun h => hh he h hS)
  have hS' := hS.resolve_left (fun h => hh (he.trans (add_comm ..)) h hR)
  obtain ⟨x,hx,rfl⟩ := hR'
  obtain ⟨y,hy,rfl⟩ := hS'
  have hn : x*y≠1 := by
    intro h
    have hu := unit_ne (root_unit (positive d.odd) hx)
    have hv : y=x⁻¹ := by apply mul_left_cancel₀ hu;rw [h,mul_inv_cancel₀ hu]
    apply hz
    rw [he,Multiset.sum_add,packet_sum hw,packet_sum hw,hv,inv_inv]
    ring
  have hu := unit_ne (root_unit (positive d.odd) hx)
  have hv := unit_ne (root_unit (positive d.odd) hy)
  have hprod := d.all_product
  rw [he,Multiset.prod_add,packet_prod hw,packet_prod hw] at hprod
  refine (show Matched m U e f ω x y from ⟨hw,hp,hx,hy,positive d.odd,d.distinct,hn,he,?_⟩).typed
  rw [←hprod]
  field_simp

end Panel
end Fu

end Directions.BandGap.Lift
