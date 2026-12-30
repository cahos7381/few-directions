/- Few Directions Project. Apache-2.0. -/
module

public import Directions.LocalRoots

/-!
# Hasse derivatives and interpolation on separated residue classes

For a nonconstant polynomial constant on each of r residue classes of
a finite set A we prove |A| + k ≤ deg H + r(k+L), where L bounds the
valuation of each binomial coefficient with lower index k.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse

variable {F : Type*} [Field F]

theorem shifted_coeff (H : F[X]) (a : F) (k j : ℕ) :
    (taylor a (hasseDeriv k H)).coeff j =
      ((j+k).choose k : F) * (taylor a H).coeff (j+k) := by
  rw [taylor_coeff,taylor_coeff,← LinearMap.comp_apply,hasseDeriv_comp,
    LinearMap.smul_apply,eval_smul,nsmul_eq_mul,Nat.choose_symm_add (a:=j)]

theorem hasse_ne_zero (H : F[X]) (k : ℕ) (hd : k ≤ H.natDegree) (hk : 0 < k)
    (hn : (H.natDegree.choose k : F) ≠ 0) : hasseDeriv k H ≠ 0 := by
  have hne : H ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hd
    omega
  intro e
  have h := congrArg (fun f : F[X] => f.coeff (H.natDegree-k)) e
  simp only [hasseDeriv_coeff,Nat.sub_add_cancel hd,coeff_natDegree,coeff_zero] at h
  exact mul_ne_zero hn (leadingCoeff_ne_zero.mpr hne) h

namespace Gauge

variable (V : Gauge F)

theorem choose_high (H : F[X]) (a t : F) (k L : ℕ)
    (hk : 0 < k)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ H.natDegree →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ))
    (b : ℤ) (hb : ∀ j, V.ge b ((taylor a (hasseDeriv k H)).coeff j)) :
    ∀ i ≥ k, V.ge (b-L) ((taylor a H - C t).coeff i) := by
  intro i hi
  rw [coeff_sub,coeff_C,ite_eq_right (by omega : i ≠ 0),sub_zero]
  by_cases he : (taylor a H).coeff i = 0
  · exact Or.inl he
  have hd : i ≤ H.natDegree := by
    by_contra! hn
    apply he
    exact coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])
  obtain ⟨hn,hv⟩ := hbin i hi hd
  have hj := hb (i-k)
  rw [shifted_coeff,Nat.sub_add_cancel hi] at hj
  have hg := V.le_ord hj (mul_ne_zero hn he)
  rw [V.mul hn he] at hg
  exact Or.inr (by omega)

theorem low_hasse (A : Finset F) (H : F[X]) (a t : F) (k L : ℕ)
    (hk : 0 < k)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ H.natDegree →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ))
    (ha : ∀ x ∈ A, V.ge 1 (x-a)) (he : ∀ x ∈ A, H.eval x = t)
    (b : ℤ) (hb : ∀ j, V.ge b ((taylor a (hasseDeriv k H)).coeff j)) :
    V.low (b+1) (taylor a (hasseDeriv k H)) (A.card-(k+L)) := by
  intro j hj
  have hg := V.choose_high H a t k L hk hbin b hb
  have hr (x) (hx : x ∈ A) : (taylor a H - C t).eval (x-a) = 0 := by
    rw [eval_sub,taylor_eval_sub,he x hx,eval_C,sub_self]
  have hv := V.coeff_of_shifted_roots A a ha hr (fun i hi => hg i (by omega)) (j+k)
  rw [coeff_sub,coeff_C,ite_eq_right (by omega : j+k ≠ 0),sub_zero] at hv
  rw [shifted_coeff]
  exact V.ge_of_le (by omega) (V.ge_mul (V.ge_natCast _) hv)

theorem orders_le (S : Finset F) (g : F[X]) (r : F → ℕ) (hc : S.Nonempty)
    (hg : g ≠ 0) (hsep : ∀ a ∈ S, ∀ d ∈ S, a ≠ d → V.ord (a-d) = 0)
    (horder : ∀ a ∈ S, ∀ b, (∀ j, V.ge b ((taylor a g).coeff j)) →
      V.low (b+1) (taylor a g) (r a)) :
    ∑ a ∈ S, r a ≤ g.natDegree := by
  let value (z : F × ℕ) := (taylor z.1 g).coeff z.2
  let T := (S ×ˢ range (g.natDegree+1)).filter (fun z => value z ≠ 0)
  have hn : T.Nonempty := by
    obtain ⟨a,ha⟩ := hc
    refine ⟨(a,g.natDegree),mem_filter.mpr ⟨mem_product.mpr ⟨ha,
      mem_range.mpr (Nat.lt_succ_self _)⟩,?_⟩⟩
    simpa only [value,coeff_taylor_natDegree] using
      (show g.leadingCoeff ≠ 0 from leadingCoeff_ne_zero.mpr hg)
  obtain ⟨z,hz,hm⟩ := T.exists_min_image (fun y => V.ord (value y)) hn
  let b := V.ord (value z)
  have hb (a) (ha : a ∈ S) (j) : V.ge b ((taylor a g).coeff j) := by
    by_cases he : (taylor a g).coeff j = 0
    · exact Or.inl he
    have hj : j < g.natDegree+1 := by
      by_contra! hn'
      exact he (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega))
    exact Or.inr (hm (a,j) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_range.mpr hj⟩,he⟩))
  by_contra! h
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have hf := V.all_coeff_of_orders S hsep g.natDegree r le_rfl h
    (fun a ha => horder _ ha b (hb _ ha)) z.1 (mem_product.mp hz).1 z.2
  have hp : b+1 ≤ b := V.le_ord hf he
  omega

theorem cardinal_small_degree (A : Finset F) (H : F[X]) (t : F)
    (hh : 0 < H.natDegree) (he : ∀ x ∈ A, H.eval x = t) :
    A.card ≤ H.natDegree := by
  by_contra! h
  have hd := natDegree_sub_le H (C t)
  rw [natDegree_C,max_eq_left (Nat.zero_le _)] at hd
  have he' := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (H-C t)
    (f:=fun x : A => (x:F)) Subtype.val_injective
    (fun x => by rw [eval_sub,he _ x.property,eval_C,sub_self])
    (by simpa using hd.trans_lt h)
  rw [sub_eq_zero.mp he',natDegree_C] at hh
  omega

end Gauge

theorem bound (V : Gauge F) (A C : Finset F) (H : F[X]) (k L : ℕ)
    (hc : C.Nonempty) (hh : 0 < H.natDegree) (hk : 0 < k)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ H.natDegree →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ))
    (hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → V.ord (a-b) = 0)
    (hcover : ∀ x ∈ A, ∃ a ∈ C, V.ge 1 (x-a))
    (hconst : ∀ a ∈ C, ∃ t : F, ∀ x ∈ A, V.ge 1 (x-a) → H.eval x = t) :
    A.card + k ≤ H.natDegree + C.card*(k+L) := by
  let B (a) := A.filter fun x => V.ge 1 (x-a)
  have hs : A.card ≤ ∑ a ∈ C, (B a).card := by
    apply le_trans _ card_biUnion_le
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,he⟩ := hcover _ hx
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,he⟩⟩
  by_cases hd : k ≤ H.natDegree
  · let r (a) := (B a).card - (k+L)
    have hg := hasse_ne_zero H k hd hk (hbin _ hd le_rfl).1
    have ht : ∑ a ∈ C, r a ≤ (hasseDeriv k H).natDegree := by
      apply V.orders_le C _ r hc hg hsep
      intro a ha b hb
      obtain ⟨t,ht⟩ := hconst _ ha
      exact V.low_hasse (B a) H a t k L hk hbin (fun _ hx => (mem_filter.mp hx).2)
        (fun _ hx => ht _ (mem_filter.mp hx).1 (mem_filter.mp hx).2) b hb
    have hu := ht.trans (natDegree_hasseDeriv_le H k)
    have hw : A.card ≤ (∑ a ∈ C, r a) + C.card*(k+L) := by
      apply hs.trans
      rw [← sum_const_nat (s:=C) (m:=k+L) (f:=fun _ => k+L) (fun _ _ => rfl),
        ← sum_add_distrib]
      exact sum_le_sum fun a _ => by unfold r; omega
    omega
  push Not at hd
  have hsmall : A.card ≤ C.card*H.natDegree := by
    apply hs.trans
    rw [← sum_const_nat (s:=C) (m:=H.natDegree) (f:=fun _ => H.natDegree) (fun _ _ => rfl)]
    apply sum_le_sum
    intro a ha
    obtain ⟨t,ht⟩ := hconst _ ha
    exact Gauge.cardinal_small_degree (B a) H t hh
      (fun _ hx => ht _ (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have hn := card_pos.mpr hc
  have hj := Nat.mul_le_mul_left C.card (Nat.le_add_right k L)
  nlinarith

end Directions.LocalHasse
