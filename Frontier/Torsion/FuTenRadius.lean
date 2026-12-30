/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenFactors

/-!
# A four-cell outside the six-element branch has squared radius two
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
namespace Ten

variable {m : ℕ} {p q k s : ℂ}

theorem free_axis (hp : p≠0) (ha : AxisFree (chord p)) (hm : 0<m) :
    (p/conj p)^m≠1 := by
  intro h
  have hn : conj p≠0 := by simpa using hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (p/conj p) (by decide : 0<2)
  have he := (eq_div_iff hn).mp hx
  have hu : x^(2*m)=1 := by rw [pow_mul,hx,h]
  have hv : (-x)^(2*m)=1 := by rw [pow_mul,neg_sq,hx,h]
  have hw : (chord p).Holds x (-x) := by
    rw [chord,ray_iff]
    linear_combination -he
  exact ha _ (by omega) x (-x) hu hv hw (by rw [neg_neg];exact ray_symm hw)

theorem pole_cyclotomic (_hm : 0<m) {x y z w : ℂ}
    (hx : x∈cyc m) (hy : y∈cyc m) (hz : z∈cyc m) (hw : w∈cyc m)
    (hne : z≠x) (hnd : z≠y)
    (ha : (ray p q).Holds x y) (hb : (ray p q).Holds z w) :
    p∈cyc m ∧ q∈cyc m := by
  rw [ray_iff] at ha hb
  have h : x*y-z*w≠0 := by
    intro eq
    apply mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hnd)
    linear_combination z*(ha-hb)+(1-z*q)*eq
  have hq : q=(x+y-(z+w))/(x*y-z*w) := by
    apply (eq_div_iff h).mpr
    linear_combination ha-hb
  have he : q∈cyc m := hq ▸ div_mem (sub_mem (add_mem hx hy) (add_mem hz hw))
    (sub_mem (mul_mem hx hy) (mul_mem hz hw))
  exact ⟨(show p=x+y-x*y*q by linear_combination ha) ▸
    sub_mem (add_mem hx hy) (mul_mem (mul_mem hx hy) he),he⟩

structure Radius (m : ℕ) (p k : ℂ) : Prop where
  odd : Odd m
  field : p∈cyc m
  phase : k^m=1
  cube : k^2+k+1=0
  norm : p*conj p=2
  direction : p^4+k*(conj p)^4=7*(k+1)

namespace Ready
variable (d : Ready m p)
include d

theorem field : p∈cyc m ∧ conj p∈cyc m := by
  let U := squareCell m (chord p) 1 1
  have hc : U.card=4 := d.card
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬U⊆{x,value (chord p) x} by
    intro h;have := (card_le_card h).trans card_le_two;omega)
  rw [mem_insert,mem_singleton,not_or] at hz'
  have hv {x : ℂ} (h : x∈U) :
      x∈cyc m ∧ value (chord p) x∈cyc m ∧ (chord p).Holds x (value (chord p) x) :=
    ⟨mem_cyc d.pos (mem_cell.mp h).2.1,mem_cyc d.pos (mem_cell.mp h).2.2,
      (graph_sample d.proper d.mixed).holds _ (mem_cell.mp h).1⟩
  exact pole_cyclotomic d.pos (hv hx).1 (hv hx).2.1 (hv hz).1 (hv hz).2.1 hz'.1 hz'.2
    (hv hx).2.2 (hv hz).2.2

theorem norm_two {σ : ℂ ≃+* ℂ} (hσ : Shift m σ)
    (h : σ (p*conj p)=2-(p*conj p-2)^2) : p*conj p=2 := by
  by_contra h'
  let u := 2-p*conj p
  have hu : u∈cyc m := by
    apply sub_mem _ (mul_mem d.field.1 d.field.2)
    simp
  have he : σ u=u^2 := by unfold u;rw [map_sub,map_ofNat,h];ring
  have hn : u≠0 := sub_ne_zero.mpr (Ne.symm h')
  have ht := shift_root d.pos hσ hu hn he
  have hr : conj u=u := by
    unfold u;rw [map_sub,map_ofNat,map_mul,starRingEnd_self_apply,mul_comm]
  have h₁ := unit_conj (root_unit d.twice ht)
  rw [hr,←sq,←he] at h₁
  have h₂ : u=1 := σ.injective (h₁.trans (map_one σ).symm)
  have h₃ : p*conj p=1 := by unfold u at h₂;linear_combination -h₂
  have h₄ := congrArg norm h₃
  rw [norm_mul,norm_conj,norm_one] at h₄
  exact d.regular (by nlinarith [norm_nonneg p])

theorem radius (ha : AxisFree (chord p)) (hc : 8<(dom (chord p) (2*m)).card)
    (hl : (squareCell m (chord p) (-1) 1).card≠2) :
    ∃ k : ℂ, Radius m p k := by
  obtain ⟨σ,hσ⟩ := power_galois d.twice (twice_coprime d.odd)
  have hs : Shift m σ := by
    intro z hz
    rw [hσ _ ((mem_roots d.twice).mpr (doubled_root hz)),pow_add,hz,one_mul]
  have h₁ := d.principal_prod ha hσ
  obtain ⟨k,hk,h₂⟩ := d.secondary_prod ha hσ hc hl
  have hn : conj p≠0 := by simpa using d.nonzero
  have hu : k≠1 := by
    intro he
    rw [he] at h₂
    apply free_axis d.nonzero ha (by decide : 0<2)
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn)]
    linear_combination (h₂-h₁)/2
  have hv : k≠ -1 := never_neg hk (one_pow _) d.odd
  have hw : p^4≠k*(conj p)^4 := by
    intro he
    apply free_axis d.nonzero ha (Nat.mul_pos (by decide : 0<4) d.pos)
    rw [pow_mul,div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hn),hk]
  obtain ⟨h₃,h₄⟩ := d.full ha hσ hc hl
  obtain ⟨hr,ht,he⟩ := factor_conclusion hn hu hv (hs _ hk) hw h₁ h₂
    (weighted_moment (d.plane hσ) (Or.inl rfl) hσ h₃)
    (weighted_moment (d.plane hσ) (Or.inr rfl) hσ h₄)
  have h := d.norm_two hs he
  unfold radial at hr
  unfold angular at ht
  rw [mul_assoc _ p,h] at hr
  rw [mul_assoc _ p,h] at ht
  exact ⟨k,d.odd,d.field.1,hk,by linear_combination hr/2,h,by linear_combination ht⟩

end Ready
end Ten
end Panel
end Fu

end Directions.BandGap.Lift
