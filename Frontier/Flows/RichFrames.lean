/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichInverse
public import Lift30.Incidence.CapFrames

/-!
# Local and global five-direction estimates without a uniform line cap
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Dilations Sift Escape28.Clock LineBound

theorem frame_dictionary (P : Finset ℂ) (Q : Finset Five) (s : ℂ → ℂ) :
    ((goodFrames P Q s).image (view (signed s))).card ≤ Q.card := by
  let Rel := fun (e : ℂ × ℂ) (w : Five) =>
    ∃ z, Pinned P e.1 (s e.1) e.2 z ∧ word e.1 (s e.1) e.2 z = w
  apply codebook Rel
  · intro e he
    obtain ⟨z,hf,hw⟩ := (mem_filter.mp he).2
    exact ⟨_,hw,z,hf,rfl⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ w _ ⟨z,hz,he⟩ ⟨z',hz',he'⟩
    exact LineBound.frame_view hz'.2.1 hz'.2.2 hz'.1 hz.1 (he.trans he'.symm)

theorem power_frames (K L : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {B : ℕ} {Q : Finset Five},
      LineBound P B → (B+1)^M < P.card → Q.card ≤ L*P.card →
      ∀ s : ℂ → ℂ, K*(goodFrames P Q s).card < P.card^2 := by
  obtain ⟨M,h⟩ := power_sparse K L
  exact ⟨M,fun hp hn hq s => h hp hn (valid _ s) (filter_subset ..)
    ((frame_dictionary ..).trans hq)⟩

theorem local_frames (K L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P : Finset ℂ} {B : ℕ} {Q : Finset Five},
      LineBound P B → C*B < P.card → LineBound.limit 2 C < P.card →
      Free P (tests C) → Q.card ≤ L*P.card →
      ∀ s : ℂ → ℂ, K*(goodFrames P Q s).card < P.card^2 := by
  obtain ⟨C,hc,h⟩ := local_sparse K L
  exact ⟨C,hc,fun hp hn ht hf hq s => h hp hn ht hf (valid _ s) (filter_subset ..)
    ((frame_dictionary ..).trans hq)⟩

theorem power_tickets (q K D : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {B T : ℕ} {G : ℕ → Finset ℂ},
      LineBound P B → q*(B+1)^M < T → P.card ≤ D*T →
      (∀ i < T, (G i).card ≤ K) →
      ∀ f : ℂ → ℂ, q*(goodFrames P (tickets T G) f).card < T^2 := by
  obtain ⟨M,h⟩ := power_frames (q*D^2) (q*K^5)
  refine ⟨M,?_⟩
  intro P B T G hp ht hn hg f
  let E := goodFrames P (tickets T G) f
  have hs : E ⊆ P ×ˢ P := filter_subset ..
  have h₀ : E.card ≤ P.card^2 := (card_le_card hs).trans_eq (by rw [card_product,sq])
  by_contra! he
  change T^2 ≤ q*E.card at he
  have hj : T ≤ q*P.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact he.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h₀)
  have hn' : (B+1)^M < P.card :=
    lt_of_not_ge (fun h' => ht.not_ge (hj.trans (Nat.mul_le_mul_left q h')))
  have h' := h hp hn' ((tickets_card hg).trans
    ((Nat.mul_le_mul_right _ hj).trans_eq (show q*P.card*K^5=q*K^5*P.card by ring))) f
  change q*D^2*E.card < P.card^2 at h'
  have hk : P.card^2 ≤ D^2*T^2 :=
    (Nat.pow_le_pow_left hn 2).trans_eq (by rw [mul_pow])
  exact h'.not_ge (hk.trans ((Nat.mul_le_mul_left (D^2) he).trans_eq (by ring)))

end Directions.BandGap.Lift.Rich
