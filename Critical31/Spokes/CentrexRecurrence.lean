/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexEqual

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {q : ℝ}

/-- If the two exceptional rates do not occur, only two recurrence
coefficients are left. Both endpoints of a spoke are then prescribed. -/
structure Plain (C : IndexedSpokes) (q : ℝ) where
  large : 5 ≤ C.s
  symm : C.T = 1
  rate : 2 ≤ q
  endpoints : ∀ i : ℤ, C.A i = {1,q}
  t : ℤ → ℝ
  options : ∀ i : ℤ, t i = q-1 ∨ t i = q*(q-1)
  rule : ∀ i : ℤ, C.p (i+2) = -C.p i + (t i) • C.p (i+1)

theorem plain_of_rate (hs : 5 ≤ C.s) (ht : C.T=1) (hd : ∀ i : ℤ, 1 < C.d i)
    (hq : ∀ i : ℤ, PowerList (C.A i) q) (hφ : q^2 ≠ q+1) (hδ : q^2 ≠ 2*q+1) :
    Nonempty (C.Plain q) := by
  have hs' : 3 ≤ C.s := by omega
  have G := C.layers hs' hd hq
  have h₂ (i : ℤ) : (C.A i).card = 2 := ((G i).card_bound ht).2 hφ
  have hf (i : ℤ) : C.A i = {1,q} := by
    apply eq_of_subset_of_card_le _ _ |>.symm
    · intro x hx
      rw [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact C.one _
      exact (hq _).base_mem (hd _)
    rw [h₂,card_pair (hq i).grow.ne]
  have hm (i : ℤ) : C.M i = q := by
    have he : C.M i = q^((C.A i).card-1) := (hq i).top _
    rwa [h₂,show (2:ℕ)-1=1 by decide,pow_one] at he
  have hq₂ : 2 ≤ q := by
    by_contra! hl
    have he := (G 0).equal_small ht ((G 0).regular ht hφ hδ) hl
    apply hφ
    apply he.2
    · exact (h₂ _).le
    change (C.B (0+1)).card ≤ 2
    rw [C.B_card]
    exact (h₂ _).le
  refine ⟨⟨hs,ht,hq₂,hf,fun i => (C.triple hs' i).a*q,?_,?_⟩⟩
  · intro i
    obtain ⟨j,hj,he⟩ := (G i).equal_param ht ((G i).regular ht hφ hδ)
    interval_cases j
    · rw [pow_zero,mul_one] at he
      exact Or.inr (by rw [he,mul_comm])
    · rw [pow_one] at he
      exact Or.inl he
  · intro i
    have he : C.p (i+2) = (-(C.triple hs' i).r) • C.p i +
        (C.triple hs' i).a • (C.M (i+1) • C.p (i+1)) := (C.triple hs' i).eq
    rwa [(G i).regular ht hφ hδ,neg_smul,one_smul,hm,smul_smul] at he

namespace Plain

variable {C : IndexedSpokes} (U : C.Plain q)
include U

theorem below_two : ∃ i : ℤ, U.t i < 2 := by
  by_contra! h
  let f (i : ℤ) := det (C.p 0) (C.p i)
  have e (i : ℤ) : f (i+2) = -f i + U.t i*f (i+1) := by
    unfold f
    rw [U.rule,det_add_right,det_neg_right,det_smul_right]
  have h₁ : f 0 = 0 := det_self _
  have h₂ (i : ℕ) : 0 ≤ f i ∧ f i < f (i+1) := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero,h₁]
      exact ⟨le_rfl,C.adj_pos 0⟩
    | succ i ih =>
      have he := mul_le_mul_of_nonneg_right (h i) (ih.1.trans ih.2.le)
      rw [Nat.cast_succ, show (i:ℤ)+1+1=i+2 by omega,e]
      exact ⟨ih.1.trans ih.2.le,by linarith⟩
  have hs := U.large
  obtain ⟨hlo,hhi⟩ := h₂ (C.s-1)
  rw [show ((C.s-1:ℕ):ℤ)+1=0+C.s by omega] at hhi
  have he : f (0+C.s) = 0 := by
    unfold f
    rw [C.turn,det_neg_right,det_self,neg_zero]
  exact (hlo.trans_lt hhi).ne he.symm

theorem gap_choices (i : ℤ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hd : code (u • C.p i + v • C.p (i+1)) ∈ C.D) :
    u = v ∨ u = q*v ∨ v = q*u := by
  obtain ⟨a,ha,b,hb,he⟩ := C.gap_ratio _ hu hv hd
  rw [div_eq_div_iff hv.ne' (C.pos hb).ne'] at he
  rw [U.endpoints,mem_insert,mem_singleton] at ha hb
  have hp : 0 < q := by linarith [U.rate]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · left; linarith
  · right; right; linarith
  · right; left; linarith
  left
  apply mul_right_cancel₀ hp.ne'
  linarith

end Plain

end IndexedSpokes

end Directions.Critical
