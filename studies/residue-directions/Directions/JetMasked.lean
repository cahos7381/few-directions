/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.JetGap
public import Directions.JetEffective
public import Directions.JetResidue

/-!
# A common mask on arbitrarily many residue classes

With a nonzero common mask J of degree at most t the bound is
N ≤ M + 2t + loss. No factor depending on the number of classes
is needed, and the complement of every class need only exceed t.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope

open LocalHasse

variable {F ι : Type*} [Field F] {S : Finset ι} {V : Gauge F}
  {x z : ι → F} {M N k L p e t n : ℕ} {J : F[X]}

omit [Field F] in
theorem jet_sum_sub (T : Finset F) (s : F → ℕ) (d : ℕ) :
    (∑ a ∈ T, (s a-d)) ≤ (∑ a ∈ T, s a) - d := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [sum_insert ha,sum_insert ha]
    omega

omit [Field F] in
theorem jet_mask_budget (T : Finset F) (s : F → ℕ)
    (hmin : ∀ a ∈ T, s a+k < N) (hk : 2*L+t < k) (hn : k+t < N)
    (hs : ∑ a ∈ T, s a = N) :
    (∑ a ∈ T, (s a+L-k)) + k + t < N := by
  by_cases hx : ∀ a ∈ T, s a+L ≤ k
  · rw [sum_eq_zero (fun a ha => Nat.sub_eq_zero_of_le (hx a ha))]
    omega
  push Not at hx
  obtain ⟨a,ha,ha'⟩ := hx
  have he := hmin a ha
  have hu := jet_sum_sub (T.erase a) s (k-L)
  have hp (b) : s b - (k-L) = s b+L-k := by omega
  simp only [hp] at hu
  rw [← add_sum_erase _ _ ha] at hs ⊢
  omega

theorem mask_fiber (hx : Set.InjOn x ↑S) (hj : J.natDegree ≤ t) (hj0 : J ≠ 0)
    (a : F) (hsize : (S.filter fun i => z i = a).card + t < S.card)
    (H : F[X]) (hH : H.natDegree ≤ M+t)
    (he : ∀ i ∈ S, H.eval (x i) = if a = z i then J.eval (x i) else 0) :
    (S.filter fun i => z i = a).card ≤ M+t := by
  let A := S.filter fun i => z i = a
  let B := S.filter fun i => ¬ z i = a
  have hcard : A.card + B.card = S.card := card_filter_add_card_filter_not ..
  have hb : t < B.card := by unfold A at hcard; omega
  have hne : J-H ≠ 0 := by
    intro h
    apply hj0
    have hu := hx.mono (coe_subset.mpr (filter_subset (fun i => ¬z i = a) S))
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero J (f:=fun i : B => x i)
      hu.injective (fun i => by
        obtain ⟨hi,hz⟩ := mem_filter.mp i.property
        have hg := he i hi
        rw [← sub_eq_zero.mp h,ite_eq_right (Ne.symm hz)] at hg
        exact hg) (by simpa using hj.trans_lt hb)
  by_contra! h
  apply hne
  have hu := hx.mono (coe_subset.mpr (filter_subset (fun i => z i = a) S))
  have hd : (J-H).natDegree ≤ M+t := (natDegree_sub_le ..).trans (max_le (by omega) hH)
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero (J-H) (f:=fun i : A => x i)
    hu.injective (fun i => by
      obtain ⟨hi,hz⟩ := mem_filter.mp i.property
      rw [eval_sub,he _ hi,ite_eq_left hz.symm,sub_self]) (by simpa [A] using hd.trans_lt h)

theorem mask_pieces (H U : F → F[X])
    (hH : ∀ a ∈ S.image z, (H a).natDegree ≤ M+t)
    (he : ∀ a ∈ S.image z, ∀ i ∈ S,
      (H a).eval (x i) = if a = z i then J.eval (x i) else 0)
    (hk : 0 < k) (hu : ∀ a ∈ S.image z, (U a).natDegree < k) :
    ∃ Q : F[X], Q.natDegree < M+t+k ∧
      ∀ i ∈ S, Q.eval (x i) = (J*U (z i)).eval (x i) := by
  refine ⟨∑ a ∈ S.image z, H a * U a,?_,?_⟩
  · refine (natDegree_sum_le_of_forall_le _ _ (n:=M+t+k-1) ?_).trans_lt (by omega)
    intro a ha
    exact natDegree_mul_le.trans (by have := hH a ha; have := hu _ ha; omega)
  intro i hi
  rw [eval_finsetSum,sum_eq_single_of_mem (z i) (mem_image_of_mem _ hi)]
  · rw [eval_mul,eval_mul,he _ (mem_image_of_mem _ hi) _ hi,ite_eq_left rfl]
  intro a ha hne
  rw [eval_mul,he _ ha _ hi,ite_eq_right hne,zero_mul]

theorem jet_mask_count (hx : Set.InjOn x ↑S) (hr : Residues V S x z)
    (hm : 1 < (S.image z).card)
    (hsize : ∀ a ∈ S.image z, (S.filter fun i => z i = a).card + t < S.card)
    (hj : J.natDegree ≤ t) (hj0 : J ≠ 0)
    (hi : ∀ a ∈ S.image z, ∃ H : F[X], H.natDegree ≤ M+t ∧
      ∀ i ∈ S, H.eval (x i) = if a = z i then J.eval (x i) else 0)
    (hk : 2*L+t < k)
    (hbin : ∀ i : ℕ, k ≤ i → i < S.card →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ)) :
    S.card ≤ M+t+k := by
  by_contra! hn
  let T := S.image z
  let A (a : F) := (S.filter fun i => z i = a).image x
  let s (a : F) := (A a).card
  let r (a : F) := s a+L-k
  choose! H hH hval using hi
  obtain ⟨c,hc⟩ := card_pos.mp (by unfold T; omega : 0 < T.card)
  have hs (a : F) : s a = (S.filter fun i => z i = a).card :=
    card_image_of_injOn (hx.mono (coe_subset.mpr (filter_subset ..)))
  have hmin (a) (ha : a ∈ T) : s a + k < S.card := by
    rw [hs]
    have hu := mask_fiber hx hj hj0 a (hsize _ ha) (H a) (hH _ ha) (hval _ ha)
    omega
  have hsum : ∑ a ∈ T, s a = S.card := by
    simp only [hs]
    exact (card_eq_sum_card_image z S).symm
  have hcost : (∑ a ∈ T, r a)+k+t < S.card :=
    jet_mask_budget T s hmin hk (by omega) hsum
  have hJne : taylor c J ≠ 0 := by
    intro h
    apply hj0
    have he := congrArg (taylor (-c)) h
    rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
  obtain ⟨v,w,hv,hv0,hvw,hlo,hup⟩ := V.jet_peak _ hJne
  have hJd : (taylor c J).natDegree ≤ t := by rwa [natDegree_taylor]
  let D := S.card-1-v
  have hD : k ≤ D := by unfold D; omega
  have hcost' : (∑ a ∈ T, r a) ≤ D-k := by unfold D; omega
  obtain ⟨P,hmon,hdeg,hgap,hP⟩ := V.jet_gap_test T r hc (by omega : 0 < k) hD
    hcost' hr.separate (L:=L) (fun i hi hj => hbin i hi (by unfold D at hj; omega))
  choose! U hu hz hh using hP
  obtain ⟨Q,hq,heval⟩ := mask_pieces H U hH hval (by omega : 0 < k) hu
  let f := J*P-Q
  have htop (i) (hi : S.card-1 ≤ i) : (taylor c f).coeff i = (taylor c J).coeff (i-D) := by
    unfold f
    rw [map_sub,taylor_mul,coeff_sub,coeff_eq_zero_of_natDegree_lt
      (show (taylor c Q).natDegree < i by rw [natDegree_taylor]; omega),sub_zero]
    apply jet_top_product _ _ (D:=D) _ _ hJd hgap (by omega) (by unfold D; omega)
    · rw [Monic,leadingCoeff_taylor]
      exact hmon
    rw [natDegree_taylor,hdeg]
  have he : (taylor c f).coeff (S.card-1) = (taylor c J).coeff v := by
    rw [htop _ le_rfl,show S.card-1-D = v by unfold D; omega]
  have htail (i) (hi : S.card-1 < i) : V.ge (w+1) ((taylor c f).coeff i) := by
    rw [htop _ hi.le]
    exact hup _ (by unfold D; omega)
  have htall : ∑ a ∈ T, s a ≤ S.card-1 := by
    apply V.jet_effective T s hc hr.separate (f:=f) (w:=w) (by rwa [he]) (by rwa [he]) htail
    intro a ha b hb hbound
    apply V.jet_gain_at (A a) a (J*P) Q (J*U a) L _ _ _ _ hb hbound
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [← hz]
      exact hr.close _ hi
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [heval _ hi,hz]
    · rw [← mul_sub,taylor_mul]
      intro i hi
      exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hz a ha) _) i
        (by unfold r s; omega)
    rw [← mul_sub,taylor_mul,sub_eq_add_neg]
    have hclose : V.ge 0 (a-c) := by
      by_cases e : a = c
      · rw [e,sub_self]; exact V.ge_zero _
      exact Or.inr (hr.separate _ ha _ hc e).ge
    exact V.jet_product (V.jet_translate hclose hlo) (hh _ ha)
  rw [hsum] at htall
  omega

theorem jet_masked [CharZero F] (hp : Place V p e) (hx : Set.InjOn x ↑S)
    (hr : Residues V S x z) (hn : S.card ≤ n) (hm : 1 < (S.image z).card)
    (hsize : ∀ a ∈ S.image z, (S.filter fun i => z i = a).card + t < S.card)
    (hJ : ∃ J : F[X], J.natDegree ≤ t ∧ J ≠ 0 ∧ ∀ a ∈ S.image z, ∃ H : F[X],
      H.natDegree ≤ M+t ∧ ∀ i ∈ S, H.eval (x i) = if a = z i then J.eval (x i) else 0) :
    S.card ≤ M + 2*t + loss p e n := by
  obtain ⟨J,hj,hj0,hi⟩ := hJ
  let j := Nat.log p e
  let L := e*(Nat.log p n-j)
  obtain ⟨k,hk,hu,hd⟩ := next_multiple (pow_pos hp.prime.pos j) (2*L+t)
  have hh := multiple_binomial (n:=n) V hp.prime hp.positive hp.value hd
  have he := jet_mask_count hx hr hm hsize hj hj0 hi hk (fun i hi hj => hh _ hi (hj.le.trans hn))
  unfold loss
  unfold L j at hu
  omega

end Directions.MarkedSlope
