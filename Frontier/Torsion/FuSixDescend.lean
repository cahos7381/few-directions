/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixLift

/-!
# Descent of the balanced six-term criterion to the conductor of the phase
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {p n k : ℕ} {r x : ℂ} {ι : Type*} {T U : Finset ι} {X : ι → ℂ}

theorem Shift.fixed_sum {σ : ℂ ≃+* ℂ} (d : Shift σ p n) (hp : 0<p)
    (hd : p∣n) (hx : ∀ i∈T, (X i)^(p*n)=1) (hs : σ (∑ i∈T,X i)=∑ i∈T,X i) :
    (∑ i∈T with (X i)^n=1, X i) = ∑ i∈T,X i := by
  have he (j) : ∑ i∈T, X i*((X i)^n)^j=∑ i∈T,X i := by
    simpa only [one_pow,one_mul,mul_one] using d.iter hd hx (x:=1) (one_pow _)
      (hs.trans (one_mul _).symm) j
  apply mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast hp.ne')
  calc
    _ = ∑ i∈T,∑ j∈range p,X i*((X i)^n)^j := by
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [←mul_sum]
      split
      · rename_i h
        simp [h,mul_comm]
      rename_i h
      rw [geom (show ((X i)^n)^p=1 by rw [←pow_mul,mul_comm,hx i hi]) h,mul_zero,mul_zero]
    _ = _ := by
      rw [sum_comm,sum_congr rfl (fun j _ => he j),sum_const,card_range,nsmul_eq_mul]

namespace Bad
variable (b : Bad T X (p*n) r)
include b

theorem smaller (hr : r^n=1) (hsub : U⊆T) (hx : ∀ i∈U,(X i)^n=1)
    (hs : ∑ i∈U,X i=∑ i∈T,X i) : Bad U X n r := by
  refine ⟨b.odd.of_dvd_nat (dvd_mul_left _ _),hr,b.ne,hx,?_,by rw [hs,b.eq],?_⟩
  · by_cases he : U=T
    · rw [he];exact b.split
    have hne : (T\U).Nonempty := sdiff_nonempty.mpr
      (fun h => he (Subset.antisymm hsub h))
    have hh := sum_zero_card b.odd
      (fun i hi => b.roots i ((mem_sdiff.mp hi).1)) hne
      (show ∑ i∈T\U,X i=0 by rw [sum_sdiff_eq_sub hsub,hs,sub_self])
    have hc := b.card
    rw [card_sdiff_of_subset hsub] at hh
    exact Or.inl (by omega)
  rw [hs]
  intro e
  apply b.bad
  rw [show 2*(p*n)=2*n*p by ring,pow_mul,e,one_pow]

theorem drop (hp : p.Prime) (hd : p∣n) (hr : r^n=1) (hq : r^(p^k)=1)
    (hco : ∃ j, n=p^k*j ∧ p.Coprime j) :
    ∃ Y : ι → ℂ, ∃ U : Finset ι, Bad U Y n r := by
  obtain ⟨j,hj,hc⟩ := hco
  have hn := Nat.pos_of_dvd_of_pos (dvd_mul_left n p) b.pos
  have ho := b.odd.of_dvd_nat (dvd_mul_right p n)
  obtain ⟨σ,hσ⟩ := shift_action hp.pos hn hd
  have a : Shift σ p n := hσ
  have he : σ ((1-r)*conj (1-r))=(1-r)*conj (1-r) := by
    rw [map_mul,map_conj b.pos ((cyc _).sub_mem (cyc _).one_mem (mem_cyc b.pos b.phase)),
      map_sub,map_one,a.fixed hr]
  obtain ⟨e,he₁,he₂⟩ := b.inertia (hc.pow_left (k+1))
    (by rw [hj,pow_succ',mul_assoc]) (by rw [pow_succ,pow_mul,hq,one_pow])
    σ (a.inertia hp hq b.ne) he
  have he₃ : e^(p*n)=1 := by
    rw [hj,←mul_assoc,←pow_succ',pow_mul,he₁,one_pow]
  have he₄ := a.eigen ho hd b.roots he₃ he₂ b.nz
  let : NeZero p := ⟨hp.ne_zero⟩
  have hg := Apex.edge_root b.pos
  have hgp := primitive_step hn hg
  obtain ⟨l,_,hl⟩ := hgp.eq_pow_of_pow_eq_one (show (e⁻¹)^p=1 by rw [inv_pow,he₄,inv_one])
  let u := Apex.edge (p*n)^l
  have hu : u^(p*n)=1 := by
    unfold u
    rw [←pow_mul,mul_comm l,pow_mul,hg.pow_eq_one,one_pow]
  have hu' : u^n=e⁻¹ := by unfold u;rw [←pow_mul,mul_comm l,pow_mul,hl]
  let Y : ι → ℂ := fun i => u*X i
  have b' : Bad T Y (p*n) r := b.rotate hu
  have hs : σ (∑ i∈T,Y i)=∑ i∈T,Y i := by
    unfold Y
    rw [←mul_sum,map_mul,he₂,hσ u hu,hu',mul_assoc u,inv_mul_cancel_left₀
      (unit_ne (root_unit hp.pos he₄))]
  exact ⟨Y,_,b'.smaller hr (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
    (a.fixed_sum hp.pos hd b'.roots hs)⟩

end Bad
end Six
end Fu

end Directions.BandGap.Lift
