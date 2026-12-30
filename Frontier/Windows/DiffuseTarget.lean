/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseFree
public import Frontier.Flows.RichTargetGrid

/-!
# Five-direction inverse with exceptional rays
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Motion Dilations

theorem ray_sparse (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Set ℂ} {P X : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      LineBound P B → C*B < P.card → LineBound.limit 2 C*B < P.card →
      OpenRays P G B → RayFree P G (tests C) → X.card ≤ K*P.card → Valid s X → E ⊆ X ×ˢ P →
      (E.image (view s)).card ≤ K*P.card → K*E.card < P.card^2 := by
  obtain ⟨C,hc,h⟩ := target_inverse K
  refine ⟨C,hc,?_⟩
  intro G P X B s E hb hn ht ho hf hx hv he hu
  by_contra! hm
  exact (hf.sparse ho ht).not_ge ((h hb hx hv he hm hu).resolve_left hn.not_ge)

open Sift LineBound

/-- Only the target points of the five-direction records need to pass the
local line and ratio tests. The ambient drawing has no size restriction. -/
theorem ray_frames (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Set ℂ} {P X Q : Finset ℂ} {B : ℕ}
      {V : Finset Five} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      LineBound P B → C*B < P.card → LineBound.limit 2 C*B < P.card →
      OpenRays P G B → RayFree P G (tests C) → X.card ≤ K*P.card → V.card ≤ K*P.card →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Q V s → K*E.card < P.card^2 := by
  obtain ⟨C,hc,h⟩ := ray_sparse K
  exact ⟨C,hc,fun hp hn ht ho hf hx hv he hg =>
    h hp hn ht ho hf hx (valid _ _) he
      (((card_le_card (image_mono _ hg)).trans (frame_dictionary ..)).trans hv)⟩

open Escape28.Clock

theorem ray_tickets (q K D : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Set ℂ} {P X Y : Finset ℂ} {B T : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      LineBound P B → q*D*C*B < T → q*D*LineBound.limit 2 C*B < T →
      OpenRays P W B → RayFree P W (tests C) → X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Y (tickets T G) s → q*E.card < T^2 := by
  let A := q*D^2 + q*D*K^5
  obtain ⟨C,hc,h⟩ := ray_frames A
  refine ⟨C,hc,?_⟩
  intro W P X Y B T G s E hp hn ht ho hf hx hm hg he hgood
  by_contra! hlarge
  have hT : 0 < T := by omega
  have hP : T ≤ q*D*P.card := by
    apply Nat.le_of_mul_le_mul_left _ hT
    calc
      T*T ≤ q*E.card := by rwa [sq] at hlarge
      _ ≤ q*(X.card*P.card) := Nat.mul_le_mul_left _ ((card_le_card he).trans_eq (card_product ..))
      _ ≤ q*(D*T*P.card) := by gcongr
      _ = T*(q*D*P.card) := by ring
  have h₁ : C*B < P.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (q*D))
    rw [←mul_assoc]
    exact hn.trans_le hP
  have h₂ : LineBound.limit 2 C*B < P.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (q*D))
    rw [←mul_assoc]
    exact ht.trans_le hP
  have h₃ : X.card ≤ A*P.card := by
    apply (hx.trans (Nat.mul_le_mul_left D hP)).trans
    rw [show D*(q*D*P.card) = q*D^2*P.card by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have h₄ : (tickets T G).card ≤ A*P.card := by
    apply ((tickets_card hg).trans (Nat.mul_le_mul_right _ hP)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  apply (h hp h₁ h₂ ho hf h₃ h₄ he hgood).not_ge
  calc
    P.card^2 ≤ (D*T)^2 := Nat.pow_le_pow_left hm _
    _ ≤ D^2*(q*E.card) := by rw [mul_pow];gcongr
    _ = q*D^2*E.card := by ring
    _ ≤ A*E.card := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end Directions.BandGap.Lift.Rich
