/- Few Directions Project. Apache-2.0. -/
module

public import Directions.LocalGauge

/-!
# Counting orders in pairwise distinct residue classes

We avoid passage to an algebraic closure. Once the sum of the local
orders exceeds the degree, subtracting a small constant and dividing
out one linear factor decreases both the order budget and the degree.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace Directions.LocalHasse.Gauge

variable {F : Type*} [Field F] (V : Gauge F) {b : ℤ} {n : ℕ}
  {f q : F[X]} {x y : F}

def low (b : ℤ) (f : F[X]) (n : ℕ) := ∀ j < n, V.ge b (f.coeff j)

theorem factor_low (h : V.low b ((X + C x) * q) n) (hx : x ≠ 0)
    (hu : V.ord x = 0) : V.low b q n := by
  intro j hj
  induction j with
  | zero =>
    have h0 := h 0 hj
    rw [add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul] at h0
    exact (V.ge_unit_mul_iff hx hu).mp h0
  | succ j ih =>
    have hj' := h _ hj
    rw [add_mul,coeff_add,coeff_X_mul,coeff_C_mul] at hj'
    have hv := V.ge_sub hj' (ih (by omega))
    rw [add_sub_cancel_left] at hv
    exact (V.ge_unit_mul_iff hx hu).mp hv

theorem factor_all (h : ∀ j, V.ge b (q.coeff j)) (hx : V.ge 0 x) :
    ∀ j, V.ge b (((X + C x) * q).coeff j) := by
  intro j
  rw [add_mul,coeff_add,coeff_C_mul]
  apply V.ge_add
  · cases j with
    | zero => rw [coeff_X_mul_zero]; exact V.ge_zero _
    | succ j => rw [coeff_X_mul]; exact h _
  · simpa only [zero_add] using V.ge_mul hx (h j)

theorem coeff_const_ge (h : V.ge b x) (j : ℕ) : V.ge b ((C x).coeff j) := by
  rw [coeff_C]
  split
  · exact h
  · exact V.ge_zero _

theorem shifted_factor (e : f - C (f.eval x) = (X - C x) * q) (y : F) :
    taylor y f - C (f.eval x) = (X + C (y-x)) * taylor y q := by
  have h := congrArg (taylor y) e
  rw [map_sub,taylor_C,taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,← map_sub] at h
  exact h

theorem lower_orders (S : Finset F) (r : F → ℕ)
    (hsep : ∀ a ∈ S, ∀ d ∈ S, a ≠ d → V.ord (a-d) = 0)
    (ha : x ∈ S)
    (h0 : V.ge b (f.eval x))
    (hf : ∀ a ∈ S, V.low b (taylor a f) (r a))
    (e : f - C (f.eval x) = (X - C x) * q) :
    ∀ a ∈ S, V.low b (taylor a q) (if a = x then r a - 1 else r a) := by
  intro a ha'
  have h : V.low b ((X + C (a-x)) * taylor a q) (r a) := by
    rw [← shifted_factor e]
    intro j hj
    rw [coeff_sub]
    exact V.ge_sub (hf a ha' _ hj) (V.coeff_const_ge h0 _)
  split_ifs with he
  · subst a
    rw [sub_self,map_zero,add_zero] at h
    intro j hj
    simpa only [coeff_X_mul] using h (j+1) (by omega)
  exact V.factor_low h (sub_ne_zero.mpr he) (hsep _ ha' _ ha he)

theorem raise_all (h0 : V.ge b (f.eval x)) (hx : V.ge 0 (y-x))
    (e : f - C (f.eval x) = (X - C x) * q)
    (h : ∀ j, V.ge b ((taylor y q).coeff j)) :
    ∀ j, V.ge b ((taylor y f).coeff j) := by
  intro j
  have he := shifted_factor e y
  have hg := V.factor_all h hx j
  rw [← he,coeff_sub] at hg
  simpa only [sub_add_cancel] using V.ge_add hg (V.coeff_const_ge h0 j)

theorem all_coeff_of_orders (S : Finset F)
    (hsep : ∀ a ∈ S, ∀ d ∈ S, a ≠ d → V.ord (a-d) = 0)
    (n : ℕ) (r : F → ℕ)
    (hdeg : f.natDegree ≤ n) (hn : n < ∑ a ∈ S, r a)
    (hf : ∀ a ∈ S, V.low b (taylor a f) (r a)) :
    ∀ a ∈ S, ∀ j, V.ge b ((taylor a f).coeff j) := by
  induction n using Nat.strong_induction_on generalizing f r with
  | ind n ih =>
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ S, 0 < r x := by
      by_contra! he
      have hsum := sum_eq_zero (s:=S) (f:=r) (fun a ha => Nat.eq_zero_of_le_zero (he a ha))
      omega
    have h0 : V.ge b (f.eval x) := by
      simpa only [taylor_coeff_zero] using hf x hx 0 hx'
    by_cases he : f - C (f.eval x) = 0
    · have hc := sub_eq_zero.mp he
      intro a _ j
      have eq : taylor a f = C (f.eval x) := by
        calc
          taylor a f = taylor a (C (f.eval x)) := congrArg _ hc
          _ = _ := taylor_C ..
      rw [eq]
      exact V.coeff_const_ge h0 j
    obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (a:=x) (p:=f)
    have hq0 : q ≠ 0 := by
      intro e
      apply he
      rw [hq,e,mul_zero]
    have hj := natDegree_sub_le f (C (f.eval x))
    rw [hq,natDegree_mul (X_sub_C_ne_zero x) hq0,natDegree_X_sub_C,natDegree_C,max_eq_left
      (Nat.zero_le _)] at hj
    let u (a : F) := if a = x then r a - 1 else r a
    have hu : (∑ a ∈ S, u a) + 1 = ∑ a ∈ S, r a := by
      calc
        _ = (∑ a ∈ S, u a) + (∑ a ∈ S, if a = x then (1:ℕ) else 0) := by
          rw [sum_ite_eq',ite_eq_left hx]
        _ = _ := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro a _
          unfold u
          split_ifs with e
          · subst a; omega
          · omega
    have hs := ih (n-1) (by omega) u (f:=q) (by omega) (by omega) (V.lower_orders S r hsep hx h0 hf hq)
    intro a ha
    apply V.raise_all h0 _ hq (hs a ha)
    by_cases hax : a = x
    · rw [hax,sub_self]; exact V.ge_zero _
    · exact Or.inr (hsep _ ha _ hx hax).ge

end Directions.LocalHasse.Gauge
