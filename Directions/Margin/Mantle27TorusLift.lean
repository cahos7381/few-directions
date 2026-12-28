module

public import Directions.Margin.Mantle27TorusDyadic

/-!
# A fixed sign in the second coordinate and a quartic lift
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {m : ℕ} {s t : ℂ} {S T : Finset (ℂ × ℂ)} {R : Subring ℂ}

structure Slice (S : Finset (ℂ × ℂ)) (m : ℕ) (t : ℂ) : Prop where
  odd : Odd m
  sign : Sign t
  left : ∀ p ∈ S, Sign (p.1^m)
  right : ∀ p ∈ S, p.2^m = t
  vertical : ∀ T ⊆ S, ∀ x : ℂ, (∀ p ∈ T, p.1 = x) → T.card ≤ 2
  horizontal : ∀ T ⊆ S, T.card ≤ (T.image Prod.snd).card*2

/-- Here P(x)Q(y)=y and P'(x)V(y)=y². The argument x of P' is
already moved by the Frobenius power on the odd roots. -/
structure Lift (S : Finset (ℂ × ℂ)) (m : ℕ) (R : Subring ℂ) where
  P : ℂ → ℂ
  P' : ℂ → ℂ
  Q : ℂ[X]
  V : ℂ[X]
  qd : Q.natDegree ≤ 2
  vd : V.natDegree ≤ 4
  ext : O ≤ R
  half : (2:ℂ)⁻¹ ∉ R
  rel : ∀ p ∈ S, P p.1 * Q.eval p.2 = p.2
  moved : ∀ p ∈ S, P' p.1 * V.eval p.2 = p.2^2
  mem : ∀ p ∈ S, P p.1 ∈ R
  good : ∀ p ∈ S, (P p.1)⁻¹ ∈ R → (P' p.1)⁻¹ ∈ R
  bad : ∀ p ∈ S, ∀ q ∈ S, p.1^m = q.1^m → (P p.1)⁻¹ ∉ R → (P q.1)⁻¹ ∉ R → p.1 = q.1
  congr : ∀ p ∈ S, ((P p.1)^2 - p.1^m * P' p.1) / 4 ∈ R

namespace Slice

theorem ym (h : Slice S m t) {p : ℂ × ℂ} (hp : p ∈ S) :
    p.2 ∈ O ∧ p.2⁻¹ ∈ O ∧ p.2 ≠ 0 :=
  signed_mem h.odd.pos (h.right p hp) h.sign

theorem interpolate (h : Slice S m t) (hr : O ≤ R)
    (ht : T ⊆ S) (L : ℂ[X]) (hn : L.natDegree*2 < T.card)
    (he : ∀ p ∈ T, L.eval p.2 ∈ R) :
    ∀ p ∈ S, L.eval p.2 ∈ R := by
  intro p hp
  have hc := h.horizontal T ht
  apply interpolation (S:=T.image Prod.snd) _ _ _ (by omega) (hr (h.ym hp).1)
  · intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact hr (h.ym (ht hq)).1
  · intro y hy z hz hne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hz
    exact hr (separated h.odd h.sign (h.right q (ht hq)) (h.right r (ht hr')) hne)
  intro y hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact he q hq

end Slice

namespace Lift

variable (A : Lift S m R)

theorem small_bad (h : Slice S m t)
    (ht : T ⊆ S) (hs : ∀ p ∈ T, p.1^m = s)
    (hb : ∀ p ∈ T, (A.P p.1)⁻¹ ∉ R) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with hx|⟨q,hq⟩
  · simp [hx]
  exact h.vertical T ht q.1 (fun p hp => A.bad p (ht hp) q (ht hq)
    ((hs p hp).trans (hs q hq).symm) (hb p hp) (hb q hq))

theorem integral (h : Slice S m t) (hc : 8 < S.card) :
    ∀ p ∈ S, A.Q.eval p.2 ∈ R := by
  let T := S.filter (fun p => (A.P p.1)⁻¹ ∈ R)
  let U := S.filter (fun p => (A.P p.1)⁻¹ ∉ R)
  have hu : U.card ≤ 4 := by
    have h₁ : (U.filter (fun p => p.1^m = 1)).card ≤ 2 :=
      A.small_bad h ((filter_subset ..).trans (filter_subset ..))
        (fun p hp => (mem_filter.mp hp).2)
        (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    have h₂ : (U.filter (fun p => ¬ p.1^m = 1)).card ≤ 2 :=
      A.small_bad h (s:=-1) ((filter_subset ..).trans (filter_subset ..))
        (fun p hp => (h.left p (mem_filter.mp (mem_filter.mp hp).1).1).resolve_left
          (mem_filter.mp hp).2)
        (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    rw [← card_filter_add_card_filter_not (s:=U) (fun p => p.1^m = 1)]
    omega
  have ht : T.card + U.card = S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => (A.P p.1)⁻¹ ∈ R)
  have hd := A.qd
  apply h.interpolate A.ext (T:=T) (filter_subset ..) _ (by omega)
  intro p hp
  obtain ⟨hp',hr⟩ := mem_filter.mp hp
  have hy := h.ym hp'
  have hn := left_ne_zero_of_mul ((A.rel p hp').trans_ne hy.2.2)
  have hm := R.mul_mem hr (A.ext hy.1)
  rwa [← A.rel p hp',inv_mul_cancel_left₀ hn] at hm

end Lift

end Dyadic

end Directions.Biquad
