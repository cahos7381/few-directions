/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.JetPrimitive
public import Directions.JetRoots

/-!
# Effective degree in a translated chart

All centres lie in the same closed unit disc. We count the orders of
a polynomial whose high coefficients may be nonzero but are smaller
than a distinguished coefficient in that chart.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse.Gauge

variable {F : Type*} [Field F] (V : Gauge F) {b w : ℤ} {N L : ℕ}
  {f g : F[X]} {a c : F}

theorem jet_translate (h : V.ge 0 (a-c))
    (hf : ∀ i, V.ge b ((taylor c f).coeff i)) :
    ∀ i, V.ge b ((taylor a f).coeff i) := by
  intro i
  rw [← show taylor (a-c) (taylor c f) = taylor a f by rw [taylor_taylor,sub_add_cancel],
    taylor_coeff,eval_eq_sum_range]
  apply V.ge_sum
  intro j _
  rw [hasseDeriv_coeff]
  simpa only [zero_add,add_zero] using V.ge_mul (V.ge_mul (V.ge_natCast _) (hf (j+i)))
    (V.ge_pow h j)

theorem jet_product (hf : ∀ i, V.ge b (f.coeff i)) (hg : ∀ i, V.ge w (g.coeff i)) :
    ∀ i, V.ge (b+w) ((f*g).coeff i) := by
  intro i
  rw [coeff_mul]
  exact V.ge_sum _ _ fun t _ => V.ge_mul (hf _) (hg _)

theorem jet_peak (f : F[X]) (hf : f ≠ 0) :
    ∃ (v : ℕ) (w : ℤ), v ≤ f.natDegree ∧ f.coeff v ≠ 0 ∧ V.ord (f.coeff v) = w ∧
      (∀ i, V.ge w (f.coeff i)) ∧ ∀ i > v, V.ge (w+1) (f.coeff i) := by
  let S := (range (f.natDegree+1)).filter fun i => f.coeff i ≠ 0
  have hs : S.Nonempty := by
    refine ⟨f.natDegree,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),?_⟩⟩
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  obtain ⟨u,hu,hmin⟩ := exists_min_image S (fun j => V.ord (f.coeff j)) hs
  let w := V.ord (f.coeff u)
  let T := S.filter fun j => V.ord (f.coeff j) = w
  have ht : T.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image T id ht
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have hmem (i : ℕ) (hi : f.coeff i ≠ 0) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hi)),hi⟩
  have hn := (mem_filter.mp hv).2
  refine ⟨v,w,le_natDegree_of_ne_zero hn,hn,he,?_,?_⟩
  · intro i
    by_cases hi : f.coeff i = 0
    · exact Or.inl hi
    exact Or.inr (hmin i (hmem i hi))
  intro i hi
  by_cases h0 : f.coeff i = 0
  · exact Or.inl h0
  have hle : w ≤ V.ord (f.coeff i) := hmin i (hmem i h0)
  have hne : V.ord (f.coeff i) ≠ w :=
    fun e => hi.not_ge (hmax i (mem_filter.mpr ⟨hmem i h0,e⟩))
  exact Or.inr (by omega)

/-- The top coefficients may be discarded if they have strictly
larger order than the distinguished coefficient. -/
theorem jet_effective (S : Finset F) (s : F → ℕ) (hc : c ∈ S)
    (hsep : ∀ a ∈ S, ∀ d ∈ S, a ≠ d → V.ord (a-d) = 0)
    (hne : (taylor c f).coeff N ≠ 0) (hval : V.ord ((taylor c f).coeff N) = w)
    (htail : ∀ i > N, V.ge (w+1) ((taylor c f).coeff i))
    (horder : ∀ a ∈ S, ∀ b : ℤ, b ≤ w → (∀ i, V.ge b ((taylor a f).coeff i)) →
      V.low (b+1) (taylor a f) (s a)) :
    ∑ a ∈ S, s a ≤ N := by
  by_contra! hn
  let T := (range (N+1)).filter fun i => (taylor c f).coeff i ≠ 0
  have ht : T.Nonempty := ⟨N,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),hne⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image T (fun i => V.ord ((taylor c f).coeff i)) ht
  let b := V.ord ((taylor c f).coeff j)
  have hbw : b ≤ w := hval ▸ hmin N (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),hne⟩)
  have hclose (a) (ha : a ∈ S) : V.ge 0 (a-c) := by
    by_cases e : a = c
    · rw [e,sub_self]; exact V.ge_zero _
    exact Or.inr (hsep _ ha _ hc e).ge
  have hl (i : ℕ) : V.ge b ((taylor c f).coeff i) := by
    by_cases h : N < i
    · exact V.ge_of_le (by omega) (htail i h)
    by_cases he : (taylor c f).coeff i = 0
    · exact Or.inl he
    exact Or.inr (hmin i (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩))
  let g := taylor (-c) (jetSeries (N+1) (taylor c f).coeff)
  have hg : g.natDegree ≤ N := by
    unfold g
    rw [natDegree_taylor]
    simpa using jetSeries_degree (N+1) (taylor c f).coeff
  have he (i) : (taylor c g).coeff i = if i < N+1 then (taylor c f).coeff i else 0 := by
    unfold g
    rw [taylor_taylor,add_neg_cancel,taylor_zero,jetSeries_coeff]
  have hdiff (i) : V.ge (b+1) ((taylor c (f-g)).coeff i) := by
    rw [map_sub,coeff_sub,he]
    split_ifs
    · rw [sub_self]; exact V.ge_zero _
    rw [sub_zero]
    exact V.ge_of_le (by omega) (htail i (by omega))
  have hlo (a) (ha : a ∈ S) : V.low (b+1) (taylor a g) (s a) := by
    intro i hi
    have hu := V.jet_translate (hclose _ ha) hdiff i
    rw [map_sub,coeff_sub] at hu
    have hv := horder a ha b hbw (V.jet_translate (hclose _ ha) hl) i hi
    simpa only [sub_sub_cancel] using V.ge_sub hv hu
  have hu := V.all_coeff_of_orders S hsep N s hg hn hlo c hc j
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  rw [he,ite_eq_left (mem_range.mp hj)] at hu
  have hcontra : b+1 ≤ b := V.le_ord hu hj'
  omega

theorem jet_gain_at (A : Finset F) (a : F) (P Q U : F[X]) (L : ℕ)
    (ha : ∀ x ∈ A, V.ge 1 (x-a))
    (hr : ∀ x ∈ A, Q.eval x = U.eval x)
    (hzero : ∀ i < A.card+L, (taylor a (P-U)).coeff i = 0)
    (hhigh : ∀ i, V.ge (w-(L:ℤ)) ((taylor a (P-U)).coeff i))
    (hb : b ≤ w) (hbound : ∀ i, V.ge b ((taylor a (P-Q)).coeff i)) :
    V.low (b+1) (taylor a (P-Q)) A.card := by
  let W := taylor a (P-Q) - taylor a (P-U)
  have h₁ : ∀ x ∈ A, W.eval (x-a) = 0 := by
    intro x hx
    unfold W
    rw [eval_sub,taylor_eval_sub,taylor_eval_sub,eval_sub,eval_sub,hr _ hx,sub_self]
  have h₂ : ∀ i ≥ A.card, V.ge (b+A.card-i) (W.coeff i) := by
    intro i hi
    unfold W
    rw [coeff_sub]
    apply V.ge_sub (V.ge_of_le (by omega) (hbound _))
    by_cases hj : i < A.card+L
    · rw [hzero i hj]
      exact V.ge_zero _
    exact V.ge_of_le (by omega) (hhigh i)
  intro i hi
  have he := V.jet_of_shifted_roots A a ha h₁ h₂ i
  unfold W at he
  rw [coeff_sub,hzero i (by omega),sub_zero] at he
  exact V.ge_of_le (by omega) he

end Directions.LocalHasse.Gauge
