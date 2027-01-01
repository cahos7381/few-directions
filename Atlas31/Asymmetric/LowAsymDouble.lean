/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexAsymm
public import Atlas31.Asymmetric.TripodThree

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple.Layer

variable {Q : SpokeTriple} {q : ℝ} (G : Layer Q q)
include G

theorem tripod_parameters (ht : 1 < Q.T) : Tripod.Valid q Q.T := by
  obtain ⟨hr,ha⟩ := G.asymm_equal ht
  have hi := (G.asymm_double ht).2.1
  have hl : Q.T*q = q+1 := by
    have he : (Q.T-1)*q = 1 := by rw [←ha,hi,inv_mul_cancel₀ G.pos.ne']
    linarith
  refine ⟨G.grow,ht,hl,?_⟩
  have hd : code (q • Q.x + Q.T • Q.z) ∈ Q.D := by
    simpa only [one_smul] using (Q.cross _ G.leftBase _ Q.right).1
  rcases lt_trichotomy q Q.T with h|h|h
  · have hb := Q.sum_right_bound G.pos hd (by rwa [hr,mul_one])
    rw [hr,mul_one,ha] at hb
    have := div_lt_self Q.s0 G.grow
    linarith
  · exact Or.inl h
  obtain ⟨i,_,he⟩ := G.left_power Q.s0 hd (by rwa [hr,mul_one])
  rw [hr,div_eq_iff Q.pa.ne'] at he
  have hs : q^i < q^2 := by
    apply (mul_lt_mul_iff_of_pos_right Q.pa).mp
    rw [←he,hi,sq,mul_assoc,mul_inv_cancel₀ G.pos.ne',mul_one]
    linarith [div_lt_self G.pos ht]
  have hk : i < 2 := lt_of_not_ge fun hn => hs.not_ge (pow_le_pow_right₀ G.grow.le hn)
  interval_cases i
  · rw [pow_zero,one_mul,ha] at he
    exact Or.inr (Or.inl ((div_eq_iff Q.s0.ne').mp (by linarith)))
  rw [pow_one,hi,mul_inv_cancel₀ G.pos.ne'] at he
  have hh : q/Q.T = 2 := by linarith
  exact Or.inr (Or.inr ((div_eq_iff Q.s0.ne').mp hh |>.trans (two_mul _)))

end SpokeTriple.Layer

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ}

theorem double_shape (hs : 3 ≤ C.s) (ht : 1 < C.T) (hd : ∀ i, 1 < C.d i) :
    ∃ q, Tripod.Valid q C.T ∧ C.s=3 ∧ (∀ i : ℤ, C.d i=2) ∧
      (∀ i : ℤ, q ∈ C.A i) ∧ (∀ i : ℤ, C.p (i+2) = C.p (i+1) - C.p i) := by
  obtain ⟨q,hq⟩ := C.common_powers hd
  have hg := C.layers hs hd hq
  obtain ⟨hs',he⟩ := C.repeated_asymm_local hs ht hd
  refine ⟨q,(hg 0).tripod_parameters ht,hs',he,fun i => (hg i).leftBase,?_⟩
  intro i
  have hm : C.M (i+1) = q := by
    have e : (C.A (i+1)).card = 2 := he _
    have hh : C.M (i+1) = q^((C.A (i+1)).card-1) := (hq _).top _
    rwa [e,show (2:ℕ)-1=1 by decide,pow_one] at hh
  obtain ⟨hr,ha,_⟩ := (hg i).asymm_double ht
  have hh : C.p (i+2) = (-(C.triple hs i).r) • C.p i +
      (C.triple hs i).a • (C.M (i+1) • C.p (i+1)) := (C.triple hs i).eq
  rw [hr,ha,hm,neg_smul,one_smul,smul_smul,inv_mul_cancel₀ (hg i).pos.ne',one_smul] at hh
  rw [hh,sub_eq_add_neg,add_comm]

theorem spike_shape (hs : 3 ≤ C.s) (ht : 1 < C.T)
    (hd : 1 < C.d i) (hu : C.d (i+1) = 1) :
    C.s=3 ∧ C.d i=2 ∧ C.d (i+2)=1 ∧ C.T^2=2 ∧ C.T+2 ∈ C.A i ∧
      C.p (i+2) = C.p (i+1) - C.T • C.p i := by
  obtain ⟨hs',h₀,h₂,hT⟩ := C.mixed_asymm_local hs ht hd hu
  let Q := C.triple hs i
  have hb : Q.B = {1} := C.B_of_d_eq_one hu
  obtain ⟨hr,ha⟩ := Q.mid_left_large ht hb hd
  have ha' : Q.a = 1 := by
    have hh : Q.T^2 = 2 := hT
    rw [ha,hh]
    norm_num
  obtain ⟨v,hv,_,_,he⟩ := Q.mid_left_unique ht hb hd
  rw [ha',mul_one] at he
  change C.T*v-C.T=v at he
  have hv' : v = C.T+2 := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    linear_combination he - hT
  refine ⟨hs',h₀,h₂,hT,hv' ▸ hv,?_⟩
  have hh : C.p (i+2) = (-Q.r) • C.p i + Q.a • (C.M (i+1) • C.p (i+1)) := Q.eq
  rw [hr,ha',C.M_of_d_eq_one hu,one_smul,one_smul,neg_smul] at hh
  rw [hh,sub_eq_add_neg,add_comm]
  rfl

end IndexedSpokes

end Directions.Critical
