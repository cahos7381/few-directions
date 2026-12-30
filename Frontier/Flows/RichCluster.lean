/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichOrbit

/-!
# A scale bound using only target line multiplicity
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Quotients

variable {H G F : Finset Motion} {a : Motion}

theorem cluster (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hh : H.Nonempty) (hc : 0 < C)
    (he : (H^7).card ≤ C*H.card) (he' : (H^5).card ≤ C*H.card)
    (ha : ∀ f ∈ F, a⁻¹*f ∈ H) (hl : LineBound P B) (U : Finset ℂ) :
    (F.image scale).card ≤ cut C ∨
      (∑ f ∈ F, (domain P U f).card) ≤ U.card * (B*(6*C*C)) + F.card := by
  by_cases ht : (H.image scale).card ≤ cut C
  · left
    have hv : F.image scale ⊆ (H.image scale).image (a.scale*·) := by
      apply image_subset_iff.mpr
      intro f hf
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (ha f hf), by
        simp only [←scale_mul,mul_inv_cancel_left]⟩
    exact ((card_le_card hv).trans card_image_le).trans ht
  right
  have hu := (scales_or_shifts hs hh hc he).resolve_left ht
  have hg : ∃ g ∈ H, g.scale ≠ 1 := by
    by_contra! hk
    have hy : H.image scale ⊆ {1} := image_subset_iff.mpr
      (fun g hg => mem_singleton.mpr (hk g hg))
    have hw := card_le_card hy
    rw [card_singleton] at hw
    exact ht (hw.trans (show 0 < 290*C^3 by positivity))
  obtain ⟨g,hg,hg'⟩ := hg
  refine (visit_sum hs hg hg' ha hl U).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)) _)
  apply Nat.le_of_mul_le_mul_right _ (scales_pos hh)
  have hu' := (shifts_lower hs).trans (Nat.mul_le_mul_right _ hu.le)
  exact ((shifts_upper H 4).trans he').trans
    ((Nat.mul_le_mul_left C hu').trans_eq (by ring))

theorem target_loss (hl : LineBound P B) (hn : 0 < P.card)
    (hu : U.card ≤ K*P.card) (hm : P.card ≤ L*F.card)
    (hb : ∀ f ∈ F, P.card ≤ K*(domain P U f).card)
    (hs : (∑ f ∈ F, (domain P U f).card) ≤ U.card*(B*C)+F.card) :
    P.card ≤ (2*K+2*K^2*C*L)*B := by
  by_cases h : P.card ≤ 2*K
  · exact h.trans ((Nat.le_add_right ..).trans
      (Nat.le_mul_of_pos_right _ (line_positive (card_pos.mp hn) hl)))
  have hh : F.card*P.card ≤ K*(K*P.card*(B*C)+F.card) := by
    have he := sum_le_sum hb
    rw [sum_const,smul_eq_mul,←mul_sum] at he
    exact he.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hu) _)))
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [Nat.mul_le_mul_right P.card hm,Nat.mul_le_mul_left (2*L) hh,
    Nat.mul_le_mul_left (L*F.card) (le_of_not_ge h),Nat.zero_le (P.card*K*B)]

theorem tight_target (K : ℕ) (hk : 0 < K) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P U : Finset ℂ} {B : ℕ} {G : Finset Motion},
      LineBound P B → 0 < P.card → P.card ≤ K*G.card → U.card ≤ K*P.card →
      (∀ g ∈ G, P.card ≤ K*(domain P U g).card) → (G/G).card ≤ K*G.card →
      fewScales G P.card C ∨ P.card ≤ C*B := by
  let d := (2*K*K)^7*(2*K)
  let e := K*(2*K)
  have hd : 0 < d := by unfold d;positivity
  refine ⟨e+cut d+(2*K+2*K^2*(6*d*d)*e),by positivity,?_⟩
  intro P U B G hl hn hm hu hb hg
  have hp := Nat.pos_of_mul_pos_left (hn.trans_le hm)
  obtain ⟨H,hs,he,a,_,ha⟩ := control hp hg
  let F := slice G H a
  have hf : F ⊆ G := filter_subset ..
  have ht := ha.trans (Nat.mul_le_mul_left _ (slice_card G H a))
  have hh : H.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le ht))
  have h₁ (r : ℕ) (hr : r ≤ 7) : (H^r).card ≤ d*H.card := by
    apply (he r).trans
    unfold d
    rw [mul_assoc ((2*K*K)^7)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity : 0 < 2*K*K) hr) ht
  have h₂ : P.card ≤ e*F.card :=
    (hm.trans (Nat.mul_le_mul_left _ ha)).trans_eq (mul_assoc ..).symm
  rcases cluster (F := F) (a := a) hs hh hd (h₁ 7 le_rfl) (h₁ 5 (by decide))
    (fun _ h => (mem_filter.mp h).2) hl U with h|h
  · exact Or.inl ⟨F,hf,h₂.trans (Nat.mul_le_mul_right _ (by omega)),h.trans (by omega)⟩
  exact Or.inr ((target_loss hl hn hu h₂ (fun f ht => hb f (hf ht)) h).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

end Directions.BandGap.Lift.Rich
