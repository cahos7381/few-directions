/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSupport

/-!
# Excluding every prime at least eleven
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

variable {p n s : ℕ} {r E : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem rational_gap (hp : 11≤p) (hs : 0<s) (ht : s≤2) (hi : IsIntegral ℤ E)
    (he : ((p:ℂ)-s)*E=2*p) : False := by
  have hps : (s:ℚ)<p := by exact_mod_cast (show s<p by omega)
  have hn : (p:ℂ)-s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show p≠s by omega))
  have hq : IsIntegral ℤ (2*(p:ℚ)/(p-s)) := by
    rw [←isIntegral_ratCast_iff (K:=ℂ)]
    push_cast
    rw [←he,mul_div_cancel_left₀ E hn]
    exact hi
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (k:ℚ)=2*p/((p:ℚ)-s) at hk
  have h1 : (2:ℤ)<k := by
    have h : (2:ℚ)<k := by
      rw [hk,lt_div_iff₀ (sub_pos.mpr hps)]
      linarith [(by exact_mod_cast hs : (0:ℚ)<s)]
    exact_mod_cast h
  have h2 : k<(3:ℤ) := by
    have h : (k:ℚ)<3 := by
      rw [hk,div_lt_iff₀ (sub_pos.mpr hps)]
      have hnt : (s:ℚ)≤2 := by exact_mod_cast ht
      have hnp : (11:ℚ)≤p := by exact_mod_cast hp
      linarith
    exact_mod_cast h
  omega

namespace Layer
variable (d : Layer T X p n r)

include d
theorem odd_p : Odd p := d.bad.odd.of_dvd_nat (dvd_mul_right p n)
theorem odd_n : Odd n := d.bad.odd.of_dvd_nat (dvd_mul_left n p)

theorem nonempty : d.active.Nonempty := by
  by_contra he
  have hx : ∀ i∈range p,d.sums i=0 := by
    intro i hi
    by_contra h
    exact he ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  apply d.bad.nz
  rw [d.sum_eq]
  exact sum_eq_zero fun i hi => by rw [hx i hi,mul_zero]

theorem same_sparse (h : d.active.card≤2) (i j : ℕ)
    (hi : i∈d.active) (hj : j∈d.active) : d.sums i=d.sums j := by
  by_cases he : i=j
  · rw [he]
  have hh (a b) (ha : a∈d.active) (hb : b∈d.active) (he : a≠b) (hn : a≠0) :
      d.sums a=d.sums b := by
    obtain ⟨hp,hq⟩ := d.mem_active.mp ha
    have hr := d.mirror a (p-a) hp (by omega) (by omega)
    have hs : p-a∈d.active := d.mem_active.mpr ⟨by omega,hr ▸ hq⟩
    have ht : a≠p-a := by obtain ⟨k,hk⟩ := d.odd_p;omega
    have hu : b=p-a := by
      by_contra h'
      exact h.not_gt (two_lt_card.mpr ⟨a,ha,b,hb,p-a,hs,he,ht,h'⟩)
    rwa [hu]
  by_cases hn : i=0
  · exact (hh j i hj hi (Ne.symm he) (by omega)).symm
  exact hh i j hi hj he hn

theorem small_prime : p<11 := by
  by_contra! hh
  have h := d.sparse hh
  obtain ⟨j,hj⟩ := d.nonempty
  have hs : (∑ i∈d.active,d.sums i)*conj (∑ i∈d.active,d.sums i)=
      d.active.card*(∑ i∈d.active,d.sums i*conj (d.sums i)) := by
    have ht := sum_congr (s₁:=d.active) (f:=d.sums) rfl (fun i hi => d.same_sparse h i j hi hj)
    have hu (i) (hi : i∈d.active) : d.sums i*conj (d.sums i)=d.sums j*conj (d.sums j) := by
      rw [d.same_sparse h i j hi hj]
    rw [ht,sum_congr rfl hu,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
    ring
  apply rational_gap hh (card_pos.mpr d.nonempty) h
    (E:=∑ i∈d.active,d.sums i*conj (d.sums i))
  · apply IsIntegral.sum
    intro i _
    refine (d.integer d.pos i).mul ?_
    rw [Digits.sums,map_sum]
    exact integral d.pos (X:=fun j => conj (d.coeff j))
      (fun j hj => by rw [←map_pow,d.root_of_mem hj,map_one])
  rw [sub_mul,d.energy,hs]
  ring

end Layer
end Six
end Fu

end Directions.BandGap.Lift
