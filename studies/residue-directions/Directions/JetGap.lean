/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.JetPrimitive

/-!
# A prescribed gap below the highest term of a primitive

At a fixed centre c we can kill the coefficients between a prescribed
monic factor's degree and the desired top degree, without disturbing
integrality at any of the other centres. After integration this lets
us control the effective degree of a product with a common mask.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse

variable {F : Type*} [Field F] {N u v d k L D : ℕ}

theorem jet_top_product (P J : F[X]) (hm : P.Monic) (hd : P.natDegree = D)
    (hu : J.natDegree ≤ u) (hgap : ∀ i, d ≤ i → i < D → P.coeff i = 0)
    (hN : d+u ≤ N) (hD : D ≤ N) :
    (J*P).coeff N = J.coeff (N-D) := by
  rw [coeff_mul,sum_eq_single_of_mem (N-D,D)
    (show (N-D,D) ∈ antidiagonal N from mem_antidiagonal.mpr (Nat.sub_add_cancel hD))]
  · change J.coeff (N-D) * P.coeff D = _
    rw [← hd,hm.coeff_natDegree,mul_one]
  rintro ⟨i,j⟩ hij hne
  have he : i+j = N := mem_antidiagonal.mp hij
  change J.coeff i * P.coeff j = 0
  by_cases hi : u < i
  · rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi),zero_mul]
  by_cases hj : D < j
  · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega),mul_zero]
  have hj' : j ≠ D := fun h => hne (Prod.ext (by simp only; omega) h)
  rw [hgap _ (by omega) (by omega),mul_zero]

namespace Gauge

variable (V : Gauge F) {c : F}

theorem jet_monic_gap (S : Finset F) (r : F → ℕ) (N : ℕ) (hc : c ∈ S)
    (hr : (∑ a ∈ S, r a) ≤ N)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → V.ord (a-b) = 0) :
    ∃ G : F[X], G.Monic ∧ G.natDegree = N ∧
      (∀ i, (∑ a ∈ S, r a) ≤ i → i < N → (taylor c G).coeff i = 0) ∧
      ∀ a ∈ S, X^(r a) ∣ taylor a G ∧ ∀ i, V.ge 0 ((taylor a G).coeff i) := by
  let d := ∑ a ∈ S, r a
  obtain ⟨B,hmon,hdeg,hB⟩ := V.jet_monic S r d ⟨c,hc⟩ le_rfl hsep
  induction N,hr using Nat.le_induction with
  | base => exact ⟨B,hmon,hdeg,fun _ hi hj => False.elim (hj.not_ge hi),hB⟩
  | succ N hN ih =>
    obtain ⟨G,hm,hd,hgap,hG⟩ := ih
    let H := (X-C c)*G
    have hh : H.Monic := (monic_X_sub_C c).mul hm
    have hhd : H.natDegree = N+1 := by
      unfold H
      rw [natDegree_mul (X_sub_C_ne_zero _) hm.ne_zero,natDegree_X_sub_C,hd,add_comm]
    have hint (a) (ha : a ∈ S) (i) : V.ge 0 ((taylor a H).coeff i) := by
      have hclose : V.ge 0 (a-c) := by
        by_cases he : a = c
        · rw [he,sub_self]; exact V.ge_zero _
        exact Or.inr (hsep _ ha _ hc he).ge
      simpa only [pow_one,H] using V.jet_factor_power a c hclose 1 G (hG _ ha).2 i
    let z := (taylor c H).coeff d
    have hz : V.ge 0 z := hint c hc d
    have hdeg' : (C z * B).natDegree ≤ d := (natDegree_C_mul_le ..).trans hdeg.le
    have hlt : (C z * B).natDegree < H.natDegree := by unfold d at *; omega
    refine ⟨H-C z*B,hh.sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hhd,?_,?_⟩
    · intro i hi hj
      rw [map_sub,coeff_sub,taylor_mul c (C z) B,taylor_C,coeff_C_mul]
      by_cases he : i = d
      · have htop : (taylor c B).coeff d = 1 := by
          rw [← hdeg,coeff_taylor_natDegree]
          exact hmon
        rw [he,htop,mul_one]
        exact sub_self z
      have hdlt : d < i := lt_of_le_of_ne hi (Ne.symm he)
      rw [coeff_eq_zero_of_natDegree_lt (show (taylor c B).natDegree < i by
        rwa [natDegree_taylor,hdeg]),mul_zero,sub_zero]
      unfold H
      rw [taylor_mul,taylor_X_sub_C]
      cases i with
      | zero => omega
      | succ i =>
        rw [coeff_X_mul]
        exact hgap i (by unfold d at hdlt; omega) (by omega)
    intro a ha
    rw [map_sub,taylor_mul a (C z) B,taylor_C]
    constructor
    · have he : X^(r a) ∣ taylor a H := by
        unfold H
        rw [taylor_mul]
        exact dvd_mul_of_dvd_right (hG a ha).1 _
      exact dvd_sub he (dvd_mul_of_dvd_right (hB a ha).1 _)
    intro i
    rw [coeff_sub,coeff_C_mul]
    exact V.ge_sub (hint a ha i) (V.ge_mul hz ((hB a ha).2 i))

theorem jet_gap_test (S : Finset F) (r : F → ℕ)
    (hc : c ∈ S) (hk : 0 < k) (hkD : k ≤ D) (hr : (∑ a ∈ S, r a) ≤ D-k)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → V.ord (a-b) = 0)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ D →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ)) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = D ∧
      (∀ i, (∑ a ∈ S, r a)+k ≤ i → i < D → (taylor c P).coeff i = 0) ∧
      ∀ a ∈ S, ∃ U : F[X], U.natDegree < k ∧
        X^(r a+k) ∣ taylor a (P-U) ∧
        ∀ i, V.ge (-(L:ℤ)) ((taylor a (P-U)).coeff i) := by
  obtain ⟨G,hmon,hdeg,hgap,hG⟩ := V.jet_monic_gap S r _ hc hr hsep
  obtain ⟨P,hm,hd,he⟩ := jet_primitive G hkD (fun _ hi hj => (hbin _ hi hj).1) hmon hdeg
  have hvanish (a : F) (i : ℕ) (hi : k ≤ i) (hz : (taylor a G).coeff (i-k) = 0) :
      (taylor a P).coeff i = 0 := by
    by_cases hid : D < i
    · exact coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor,hd])
    have hj := shifted_coeff P a k (i-k)
    rw [Nat.sub_add_cancel hi,he,taylor_mul,taylor_C,coeff_C_mul,hz,mul_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left (hbin _ hi (by omega)).1
  refine ⟨P,hm,hd,?_,?_⟩
  · intro i hi hj
    exact hvanish _ _ (by omega) (hgap _ (by omega) (by omega))
  intro a ha
  let U := jetSeries k (taylor a P).coeff
  have hu : U.natDegree < k := (jetSeries_degree ..).trans_lt (by omega)
  have hval (i) (hi : k ≤ i) : U.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hint (j) : V.ge 0 ((taylor a (hasseDeriv k P)).coeff j) := by
    rw [he,taylor_mul,taylor_C,coeff_C_mul]
    exact V.ge_mul (V.ge_natCast _) ((hG _ ha).2 _)
  refine ⟨taylor (-a) U,by rwa [natDegree_taylor],?_,?_⟩
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,taylor_taylor,add_neg_cancel,taylor_zero,coeff_sub]
    by_cases hik : i < k
    · unfold U
      rw [jetSeries_coeff,ite_eq_left hik,sub_self]
    rw [hval i (by omega),sub_zero]
    exact hvanish _ _ (by omega) (X_pow_dvd_iff.mp (hG _ ha).1 (i-k) (by omega))
  intro i
  rw [map_sub,taylor_taylor,add_neg_cancel,taylor_zero,coeff_sub]
  by_cases hik : i < k
  · unfold U
    rw [jetSeries_coeff,ite_eq_left hik,sub_self]
    exact V.ge_zero _
  rw [hval i (by omega),sub_zero]
  have hv := V.choose_high P a 0 k L hk (fun i hi hj => hbin i hi (by omega))
    0 hint i (by omega)
  simpa using hv

end Gauge
end Directions.LocalHasse
