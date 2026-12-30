module

public import Addenda.Asymptotics.Focus29Unit

/-!
# Relative independence of actual gaps at almost every long edge

No unit, local spacing bound, angular range or growth hypothesis on the
slope set is required. Separate the appearance of a very large new gap
from the case in which the current largest gap stays comparable.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

theorem relative (r : ℕ) (hl : 0 < L) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧ 0 < N ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ E : Finset (ℂ × ℂ),
        (∀ e ∈ E, Long P B e ∧ ¬Good (slopeSet P) (angle e) r L M K) →
        q*E.card < P.card^2 := by
  induction r generalizing q with
  | zero =>
    refine ⟨1,2,1,by decide,by decide,by decide,fun P _ _ hn _ _ E he => ?_⟩
    have hu : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e hx
      apply (he e hx).2
      exact ⟨Fin.elim0,fun i => i.elim0,by intro m _; simp⟩
    rw [hu,card_empty,mul_zero]
    exact pow_pos hn _
  | succ r ih =>
    have hq' : 0 < 2*q := by positivity
    obtain ⟨H,K,N,hH,hK,hN,h⟩ := ih hq'
    have hC : 0 < factor r L := by unfold factor; omega
    obtain ⟨W,A,N',hW,hw,_,_,h'⟩ :=
      steady_independent (r+1) H hl hd hb hC hq'
    let J := K+(r+1)*L*factor r L*A
    let N₀ := N+N'+q+1
    refine ⟨W,J,N₀,hw,by unfold J; omega,by unfold N₀; omega,
      fun P hp hP hn hm hc E he => ?_⟩
    let S := slopeSet P
    have hq₀ : q < P.card := by unfold N₀ at hn; omega
    by_cases hS : 2 ≤ S.card
    · choose! u hu using fun d (hd : d ∈ S) => unit_exists hd hS hH
      let F := E.filter fun e => Good S (angle e) r L H K
      have hf : F ⊆ E := filter_subset ..
      have hs : 2*q*(E \ F).card < P.card^2 := by
        apply h P hp hP (by unfold N₀ at hn; omega) hm hc
        intro e hx
        obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
        exact ⟨(he e hx).1,fun hg => hy (mem_filter.mpr ⟨hx,hg⟩)⟩
      have ht : 2*q*F.card < P.card^2 := by
        apply h' P hp hP (by unfold N₀ at hn; omega) hm hc u
        intro e hx
        obtain ⟨hx,hg⟩ := mem_filter.mp hx
        obtain ⟨he',hk⟩ := he e hx
        obtain ⟨hm',hv,ha⟩ := hu _ he'.direction
        exact ⟨he',stable_or_good he'.direction hg hm' hv ha hW
          (by unfold J; omega) (by unfold J; omega) (by unfold J; omega) hk⟩
      linarith only [hs,ht,congrArg (q * ·) (card_sdiff_add_card_eq_card hf)]
    have ht := bounded_ticks (E:=E) (I:=range S.card) hp (fun _ hx => (he _ hx).1.mem)
      (fun _ hx => mem_range.mpr (rank_lt (he _ hx).1.direction))
    rw [card_range] at ht
    have hv : E.card ≤ P.card := ht.trans ((Nat.mul_le_mul_left P.card
      (show S.card ≤ 1 by omega)).trans (Nat.mul_one _).le)
    rw [sq]
    exact (Nat.mul_le_mul_left _ hv).trans_lt (Nat.mul_lt_mul_of_pos_right hq₀ (by omega))

end Directions.BandGap.Escape28.Clock.Focus
