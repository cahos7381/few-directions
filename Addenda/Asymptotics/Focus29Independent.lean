module

public import Addenda.Asymptotics.Focus29Windows

/-!
# Local independence with a different unit at every direction

Changing all units by a constant enlarges the upper speed but preserves
the centered density bound. Apply the finite-quotient test inductively.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

theorem Located.restrict (h : Located P B A C M s e) (hR : R ≤ M) :
    Located P B A C R s e :=
  ⟨h.1,h.2.1,(fun r hr => h.2.2.1 r (by omega)),fun l hl => h.2.2.2 l (hl.trans hR)⟩

theorem Located.scale (h : Located P B A C M s e) (hK : 0 < K) :
    Located P B A (K*C) M (fun f => K*s f) e := by
  obtain ⟨hh,hp,hd,hc⟩ := h
  refine ⟨hh,by positivity,?_,?_⟩
  · intro r hr a ha ht
    apply hd r hr a ha
    rw [mul_assoc,abs_mul,Nat.abs_cast] at ht
    exact (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hK)).trans ht
  intro r hr a ha hu hv
  rw [mul_assoc,abs_mul,Nat.abs_cast,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc r hr a ha hu hv) (Nat.cast_nonneg _)

theorem independent (r : ℕ) (hl : 0 < L) (hd : 2 ≤ D) (hb : 0 < B)
    (hA : 0 < A) (hC : 0 < C) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 0 < K ∧ 0 < N ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (s : ℂ × ℂ → ℝ) (E : Finset (ℂ × ℂ)),
        (∀ e ∈ E, Located P B A C M s e ∧ ¬Found (slopeSet P) (s e) (angle e) r L M K) →
        q*E.card < P.card^2 := by
  induction r generalizing q with
  | zero =>
    refine ⟨1,1,1,by decide,by decide,by decide,fun P _ _ hn _ _ s E he => ?_⟩
    have h : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e hx =>
      (he e hx).2 (Found.zero ..)
    rw [h,card_empty,mul_zero]
    exact pow_pos hn _
  | succ r ih =>
    have hq' : 0 < 2*q := by positivity
    obtain ⟨M,K,N,hr,hk,hN,h⟩ := ih hq'
    have hkl : 0 < K*L := Nat.mul_pos hk hl
    obtain ⟨M',J,N',_,hj,_,h'⟩ :=
      no_cover (Code r L) hd hb hA (show 0 < K*L*C by positivity) hq'
    have hj' : 0 < J := by omega
    refine ⟨M+M',J*(K*L),N+N',by omega,by positivity,by omega,
      fun P hp hP hn hm hc s E he => ?_⟩
    let F := E.filter fun e => Found (slopeSet P) (s e) (angle e) r L M K
    have hf : F ⊆ E := filter_subset ..
    have hu : 2*q*(E \ F).card < P.card^2 := by
      apply h P hp hP (by omega) hm hc s
      intro e hx
      obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
      exact ⟨(he e hx).1.restrict (by omega),fun hh' => hh (mem_filter.mpr ⟨hx,hh'⟩)⟩
    have hv : 2*q*F.card < P.card^2 := by
      apply h' P hp hP (by omega) hm hc (fun f => (↑(K*L):ℝ)*s f)
      intro e hx
      obtain ⟨hx,hw⟩ := mem_filter.mp hx
      obtain ⟨h₁,h₂⟩ := he e hx
      exact ⟨(h₁.scale hkl).restrict (by omega),hw.cover hl hk hj' h₁.2.1 h₂⟩
    linarith only [hu,hv,congrArg (q * ·) (card_sdiff_add_card_eq_card hf)]

end Directions.BandGap.Escape28.Clock.Focus
