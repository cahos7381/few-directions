/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixPrime

/-!
# Inertia controls a cyclotomic integer of prescribed norm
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

open HalfFan.Residue
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {m n q : ℕ} {r x y a b : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem val_power_diff (v : Valuation ℂ Γ) (hr : v r=1) (k : ℕ) :
    v (r^k-1)≤v (1-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show r^k*r-1=(r^k-1)*r+(r-1) by ring]
    exact v.map_add_le (by rwa [map_mul,hr,mul_one]) (v.map_sub_swap r 1).le

def Inertia (σ : ℂ ≃+* ℂ) (m : ℕ) (r : ℂ) : Prop :=
  ∀ z : ℂ, z^m=1 → ∃ i : ℕ, σ z=z*r^i

theorem sum_diff (v : Valuation ℂ Γ) (hm : 0<m) (hr : r^m=1)
    (hx : ∀ i∈T, (X i)^m=1) (σ : ℂ ≃+* ℂ) (hi : Inertia σ m r) :
    v (σ (∑ i∈T,X i)-(∑ i∈T,X i)) ≤ v (1-r) := by
  rw [map_sum,←sum_sub_distrib]
  apply v.map_sum_le
  intro i h
  obtain ⟨k,hk⟩ := hi (X i) (hx i h)
  rw [hk,←mul_sub_one,map_mul,val_unit v hm (hx i h),one_mul]
  exact val_power_diff v (val_unit v hm hr) k

theorem product_move (v : Valuation ℂ Γ) {d : Γ} (ha : v (a-x)≤d) (hb : v (b-y)≤d)
    (he : v x*v y=d*d) (hf : v a*v b=d*d) : v a≤v x := by
  rcases le_or_gt d (v x) with h|h
  · rw [show a=(a-x)+x by abel]
    exact v.map_add_le (ha.trans h) le_rfl
  have hd : 0<d := zero_le.trans_lt h
  have hy : d<v y := by
    by_contra! h'
    exact (mul_lt_mul_of_pos_right h hd).not_ge
      (he.symm.trans_le (mul_le_mul_of_nonneg_left h' zero_le))
  have hv : v b=v y := v.map_eq_of_sub_lt (hb.trans_lt hy)
  rw [hv] at hf
  exact le_of_mul_le_mul_right (hf.trans he.symm).le (hd.trans hy)

namespace Bad
variable (d : Bad T X m r)
include d

theorem move_ratio (σ : ℂ ≃+* ℂ) (hi : Inertia σ m r)
    (he : σ ((1-r)*conj (1-r))=(1-r)*conj (1-r)) :
    (σ (∑ i∈T,X i)/(∑ i∈T,X i))^(2*m)=1 := by
  let s := ∑ i∈T,X i
  have hs : s∈cyc m := within d.pos d.roots
  have hf : σ s * conj (σ s)=s*conj s := by
    rw [←map_conj d.pos hs,←map_mul]
    change σ ((∑ i∈T,X i)*conj (∑ i∈T,X i))=(∑ i∈T,X i)*conj (∑ i∈T,X i)
    rw [d.eq,he]
  apply unit_order d.pos ((cyc m).div_mem (map_cyc d.pos hs σ) hs) _ (divided_unit hf d.nz)
  by_contra h
  obtain ⟨V,hv⟩ := finite_place h
  let v := V.valuation
  have ha : v (σ s-s)≤v (1-r) := sum_diff v d.pos d.phase d.roots σ hi
  have hb : v (conj (σ s)-conj s)≤v (1-r) := by
    rw [←map_conj d.pos hs]
    unfold s
    rw [map_sum]
    exact sum_diff v d.pos d.phase (X:=fun i => conj (X i))
      (fun i h => by rw [←map_pow,d.roots _ h,map_one]) σ hi
  have hx : v s * v (conj s)=v (1-r)*v (1-r) := by
    unfold s
    rw [←map_mul,d.eq,map_mul,map_sub (conj : ℂ →+* ℂ), map_one (conj : ℂ →+* ℂ),
      ←Complex.inv_eq_conj (root_unit d.pos d.phase)]
    congr 1
    have hr := unit_ne (root_unit d.pos d.phase)
    rw [show 1-r⁻¹=(r-1)/r by field_simp,map_div₀,val_unit v d.pos d.phase,div_one,
       v.map_sub_swap r 1]
  have hy : v (σ s)*v (conj (σ s))=v (1-r)*v (1-r) := by
    rw [←map_mul,hf,map_mul,hx]
  change 1<v (σ s/s) at hv
  rw [map_div₀,one_lt_div₀ (show 0<v s from pos_iff_ne_zero.mpr
    (by simpa only [ne_eq,map_eq_zero] using d.nz))] at hv
  exact hv.not_ge (product_move v ha hb hx hy)

theorem inertia (hqn : q.Coprime n) (hm : m=q*n) (hr : r^q=1)
    (σ : ℂ ≃+* ℂ) (hi : Inertia σ m r)
    (he : σ ((1-r)*conj (1-r))=(1-r)*conj (1-r)) :
    ∃ e : ℂ, e^q=1 ∧ σ (∑ i∈T,X i)=e*(∑ i∈T,X i) := by
  have hq := Nat.pos_of_dvd_of_pos (show q∣m by rw [hm];exact dvd_mul_right _ _) d.pos
  have hn := Nat.pos_of_dvd_of_pos (show n∣m by rw [hm];exact dvd_mul_left _ _) d.pos
  have hc : q.Coprime (2*n) := Nat.Coprime.mul_right
    (Nat.coprime_two_right.mpr (d.odd.of_dvd_nat (hm ▸ dvd_mul_right q n))) hqn
  let s := ∑ i∈T,X i
  refine ⟨σ s/s,?_,(div_mul_cancel₀ _ d.nz).symm⟩
  obtain ⟨V,hv,hd⟩ := d.place
  let v := V.valuation
  have hq' := kernel_order hq ((mem_roots hq).mpr hr) d.ne hd
  apply coprime_kill (by omega : 0<2*n) hc hq' _ _ hq
  · rw [show q*(2*n)=2*m by rw [hm];ring]
    exact d.move_ratio σ hi he
  rw [div_sub_one (show s≠0 from d.nz),map_div₀,div_lt_one₀
    (show 0<v s from pos_iff_ne_zero.mpr (by simpa only [ne_eq,map_eq_zero] using d.nz))]
  exact (sum_diff v d.pos d.phase d.roots σ hi).trans_lt hv

end Bad
end Six
end Fu

end Directions.BandGap.Lift
