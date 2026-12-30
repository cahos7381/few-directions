module

public import Addenda.Asymptotics.Focus29Budget

/-!
# Absolute separation in a locally chosen unit

Each center chooses a different scale. One gap within H ranks must be
large and the gaps up to a wider rank horizon must be bounded.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}
variable {u : ℝ → ℝ} {W : ℕ}

theorem keep (hp : Wiring.Regular P) (hm : (lines P).card ≤ D*P.card)
    (hD : 0 < D) (hC : 0 < C) (q : ℕ)
    (hh : ∀ e ∈ E, Long P B e ∧
      Steady (slopeSet P) H C (horizon H (4*q*D*cost H C) M) (u (angle e)) (angle e)) :
    ∃ F ⊆ E, 2*q*E.card ≤ 2*q*F.card+P.card^2 ∧
      ∀ e ∈ F, Located P B (4*q*D*cost H C) C M (fun f => u (angle f)) e := by
  let S := slopeSet P
  let A := 4*q*D*cost H C
  let V := E.image angle
  let U := V.filter fun d => ¬CountTo S A M (u d) d
  have hv (d) (hd : d ∈ V) : Steady S H C (horizon H A M) (u d) d := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact (hh e he).2
  have hc : S.card ≤ D*P.card := by
    rw [card_lines] at hm
    exact card_image_le.trans hm
  have hu : 2*q*U.card ≤ P.card := by
    have h := (few_excess hC (4*q*D) hv).trans (Nat.mul_le_mul_left 2 hc)
    change 4*q*D*U.card ≤ _ at h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
    linarith only [h]
  let G := E.filter fun e => angle e ∈ U
  have hg : G ⊆ E := filter_subset ..
  have hb : E ⊆ Sectors.pairs P := fun e he => (hh e he).1.mem
  have hw : 2*q*G.card ≤ P.card^2 := by
    have ha : G.card ≤ P.card*(U.image (rank S)).card :=
      bounded_ticks hp (hg.trans hb) (fun _ h => mem_image_of_mem _ (mem_filter.mp h).2)
    have ht := ha.trans (Nat.mul_le_mul_left _ card_image_le)
    linarith only [Nat.mul_le_mul_left (2*q) ht,Nat.mul_le_mul_left P.card hu]
  refine ⟨E \ G,sdiff_subset,?_,?_⟩
  · linarith only [hw,congrArg (2*q * ·) (card_sdiff_add_card_eq_card hg)]
  intro e hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hl,hs⟩ := hh e hx
  refine ⟨hl,hs.2.1,?_,hs.calm (by unfold horizon; omega)⟩
  by_contra h
  exact hx' (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨mem_image_of_mem _ hx,h⟩⟩)

theorem steady_independent (r H : ℕ) (hl : 0 < L) (hd : 2 ≤ D) (hb : 0 < B)
    (hC : 0 < C) (hq : 0 < q) :
    ∃ W K N : ℕ, H ≤ W ∧ 0 < W ∧ 0 < K ∧ 0 < N ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (u : ℝ → ℝ) (E : Finset (ℂ × ℂ)),
        (∀ e ∈ E, Long P B e ∧ Steady (slopeSet P) H C W (u (angle e)) (angle e) ∧
          ¬Found (slopeSet P) (u (angle e)) (angle e) r L W K) →
        q*E.card < P.card^2 := by
  have hD : 0 < D := by omega
  let A := 4*q*D*cost H C
  have hA : 0 < A := by unfold A cost; positivity
  obtain ⟨M,K,N,hM,hK,hN,h⟩ := independent r hl hd hb hA hC (show 0 < 2*q by positivity)
  let W := horizon H A M
  have hm' : M ≤ W := by unfold W horizon; omega
  refine ⟨W,K,N,by unfold W horizon; omega,by omega,hK,hN,fun P hp hP hn hm hc u E he => ?_⟩
  obtain ⟨F,hF,hw,hf⟩ := keep (M:=M) hp hm hD hC q
    (u:=u) (E:=E) (H:=H) (B:=B) (fun e hx => ⟨(he e hx).1,(he e hx).2.1⟩)
  have hi := h P hp hP hn hm hc (fun f => u (angle f)) F (by
    intro e hx
    refine ⟨hf e hx,?_⟩
    rintro ⟨p,hp',ht⟩
    refine (he e (hF hx)).2.2 ⟨p,fun i => ?_,ht⟩
    obtain ⟨h₁,h₂,h₃⟩ := hp' i
    exact ⟨h₁,by omega,by omega⟩)
  linarith only [hw,hi]

end Directions.BandGap.Escape28.Clock.Focus
