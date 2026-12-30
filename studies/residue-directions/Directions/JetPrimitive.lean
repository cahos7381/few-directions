/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.LocalHasse

/-!
# Constructing a test polynomial with long gaps in its Taylor series

Prescribe zeros of a Hasse derivative, then take a monic primitive.
The denominator of the primitive is controlled by one binomial estimate.
The centres need only have pairwise differences of order zero.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse

variable {F : Type*} [Field F] {k L D : ℕ}

def jetSeries (n : ℕ) (u : ℕ → F) : F[X] := ∑ i ∈ range n, monomial i (u i)

theorem jetSeries_coeff (n : ℕ) (u : ℕ → F) (i : ℕ) :
    (jetSeries n u).coeff i = if i < n then u i else 0 := by
  unfold jetSeries
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply,sum_ite_eq,mem_range]

theorem jetSeries_degree (n : ℕ) (u : ℕ → F) : (jetSeries n u).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [jetSeries_coeff,ite_eq_right (by omega : ¬ i < n)]

theorem jet_primitive (G : F[X]) (hk : k ≤ D)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ D → (i.choose k : F) ≠ 0)
    (hm : G.Monic) (hd : G.natDegree = D-k) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = D ∧
      hasseDeriv k P = C (D.choose k : F)*G := by
  let u (i : ℕ) := (D.choose k : F) * G.coeff (i-k) / (i.choose k : F)
  let P := jetSeries (D+1) u
  have hl : P.coeff D = 1 := by
    unfold P
    rw [jetSeries_coeff,ite_eq_left (Nat.lt_succ_self D)]
    unfold u
    rw [← hd,hm.coeff_natDegree,mul_one,div_self (hbin D hk le_rfl)]
  have hdeg : P.natDegree = D := natDegree_eq_of_le_of_coeff_ne_zero
    (by simpa using jetSeries_degree (D+1) u) (hl ▸ one_ne_zero)
  have hmon : P.Monic := by rw [Monic,← coeff_natDegree,hdeg,hl]
  refine ⟨P,hmon,hdeg,?_⟩
  ext j
  unfold P
  rw [hasseDeriv_coeff,jetSeries_coeff,coeff_C_mul]
  split_ifs with hj
  · unfold u
    rw [Nat.add_sub_cancel,mul_div_cancel₀ _ (hbin (j+k) (by omega) (by omega))]
  rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < j by omega),mul_zero,mul_zero]

namespace Gauge

variable (V : Gauge F)

theorem jet_factor_power (a c : F) (h : V.ge 0 (a-c)) (r : ℕ) (G : F[X])
    (hG : ∀ i, V.ge 0 ((taylor a G).coeff i)) :
    ∀ i, V.ge 0 ((taylor a ((X-C c)^r * G)).coeff i) := by
  induction r with
  | zero => simpa using hG
  | succ r ih =>
    rw [pow_succ',mul_assoc,taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,← map_sub]
    exact V.factor_all ih h

theorem jet_factor_prod (S : Finset F) (a : F) (r : F → ℕ) (G : F[X])
    (hsep : ∀ c ∈ S, V.ge 0 (a-c))
    (hG : ∀ i, V.ge 0 ((taylor a G).coeff i)) :
    ∀ i, V.ge 0 ((taylor a ((∏ c ∈ S, (X-C c)^(r c)) * G)).coeff i) := by
  induction S using Finset.induction_on with
  | empty => simpa using hG
  | @insert c S hc ih =>
    rw [prod_insert hc,mul_assoc]
    exact V.jet_factor_power _ _ (hsep _ (mem_insert_self ..)) _ _
      (ih (fun _ hx => hsep _ (mem_insert_of_mem hx)))

theorem jet_monic (S : Finset F) (r : F → ℕ) (N : ℕ)
    (hs : S.Nonempty) (hr : (∑ a ∈ S, r a) ≤ N)
    (hsep : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → V.ord (a-c) = 0) :
    ∃ G : F[X], G.Monic ∧ G.natDegree = N ∧
      ∀ a ∈ S, X^(r a) ∣ taylor a G ∧ ∀ i, V.ge 0 ((taylor a G).coeff i) := by
  obtain ⟨c,hc⟩ := hs
  let t := N - ∑ a ∈ S, r a
  let f (a : F) := (X-C a)^(r a)
  have hmon : ∀ a ∈ S, (f a).Monic := fun a _ => (monic_X_sub_C a).pow _
  have hm := monic_prod_of_monic S f hmon
  have hu := (monic_X_sub_C c).pow t
  refine ⟨(∏ a ∈ S, f a) * (X-C c)^t,hm.mul hu,?_,?_⟩
  · rw [natDegree_mul hm.ne_zero hu.ne_zero,natDegree_prod_of_monic _ _ hmon]
    simp only [f,natDegree_pow,natDegree_X_sub_C,mul_one]
    unfold t
    omega
  intro a ha
  have hlocal (b) (hb : b ∈ S) : V.ge 0 (a-b) := by
    by_cases he : a = b
    · rw [he,sub_self]
      exact V.ge_zero _
    exact Or.inr (hsep _ ha _ hb he).ge
  constructor
  · obtain ⟨q,hq⟩ := dvd_prod_of_mem f ha
    rw [hq,mul_assoc,taylor_mul]
    unfold f
    rw [taylor_pow,taylor_X_sub_C]
    exact dvd_mul_right ..
  apply V.jet_factor_prod S a r _ hlocal
  simpa using V.jet_factor_power _ _ (hlocal c hc) t 1
    (fun i => by
      rw [taylor_one]
      simpa using V.coeff_const_ge (Or.inr V.ord_one.ge : V.ge 0 1) i)

theorem jet_test (S : Finset F) (r : F → ℕ)
    (hs : S.Nonempty) (hk : 0 < k) (hkD : k ≤ D) (hr : (∑ a ∈ S, r a) ≤ D-k)
    (hsep : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → V.ord (a-c) = 0)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ D →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ)) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = D ∧ ∀ a ∈ S, ∃ U : F[X],
      U.natDegree < k ∧ (∀ i < r a+k, (taylor a (P-U)).coeff i = 0) ∧
      ∀ i ≥ r a+k, V.ge (-(L:ℤ)) ((taylor a (P-U)).coeff i) := by
  obtain ⟨G,hmon,hdeg,hG⟩ := V.jet_monic S r _ hs hr hsep
  obtain ⟨P,hm,hd,he⟩ := jet_primitive G hkD (fun _ hi hj => (hbin _ hi hj).1) hmon hdeg
  refine ⟨P,hm,hd,?_⟩
  intro a ha
  let U := jetSeries k (taylor a P).coeff
  have hu : U.natDegree < k := (jetSeries_degree ..).trans_lt (by omega)
  have hval (i) (hi : k ≤ i) : U.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hint (j) : V.ge 0 ((taylor a (hasseDeriv k P)).coeff j) := by
    rw [he,taylor_mul,taylor_C,coeff_C_mul]
    exact V.ge_mul (V.ge_natCast _) ((hG _ ha).2 _)
  refine ⟨taylor (-a) U,by rwa [natDegree_taylor],?_,?_⟩
  · intro i hi
    rw [map_sub,taylor_taylor,add_neg_cancel,taylor_zero,coeff_sub]
    by_cases hik : i < k
    · unfold U
      rw [jetSeries_coeff,ite_eq_left hik,sub_self]
    rw [hval i (by omega),sub_zero]
    by_cases hid : D < i
    · exact coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor,hd])
    have hz := X_pow_dvd_iff.mp (hG _ ha).1 (i-k) (by omega)
    have hj := shifted_coeff P a k (i-k)
    rw [Nat.sub_add_cancel (by omega : k ≤ i),he,taylor_mul,taylor_C,coeff_C_mul,hz,mul_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left (hbin _ (by omega) (by omega)).1
  · intro i hi
    rw [map_sub,taylor_taylor,add_neg_cancel,taylor_zero,coeff_sub,hval i (by omega),sub_zero]
    have hv := V.choose_high P a 0 k L hk (fun i hi hj => hbin i hi (by omega))
      0 hint i (by omega)
    simpa using hv

end Gauge
end Directions.LocalHasse
