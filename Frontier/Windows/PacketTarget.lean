/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichTargetGrid

/-!
# A power bound with the line cap imposed only on the target
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Motion Dilations Sift LineBound Escape28.Clock

theorem target_large (q K D : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P X Y : Finset ℂ} {T : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Y (tickets T G) s → 0 < T → T^2 ≤ q*E.card →
      T ≤ q*D*P.card ∧ (∀ B, LineBound P B → P.card ≤ C*B ∨ P.card^3 ≤ C*additive P) := by
  let A := q*D^2 + q*D*K^5
  obtain ⟨C,hc,h⟩ := target_inverse A
  refine ⟨C,hc,?_⟩
  intro P X Y T G s E hx hm hg he hgood hT hlarge
  have hP : T ≤ q*D*P.card := by
    apply Nat.le_of_mul_le_mul_left _ hT
    calc
      T*T ≤ q*E.card := by rwa [sq] at hlarge
      _ ≤ q*(X.card*P.card) := Nat.mul_le_mul_left _ ((card_le_card he).trans_eq (card_product ..))
      _ ≤ q*(D*T*P.card) := by gcongr
      _ = T*(q*D*P.card) := by ring
  have h₃ : X.card ≤ A*P.card := by
    apply (hx.trans (Nat.mul_le_mul_left D hP)).trans
    rw [show D*(q*D*P.card) = q*D^2*P.card by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have h₄ : (tickets T G).card ≤ A*P.card := by
    apply ((tickets_card hg).trans (Nat.mul_le_mul_right _ hP)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  refine ⟨hP,fun B hp => h hp h₃ (valid _ s) he ?_
    (((card_le_card (image_mono _ hgood)).trans (frame_dictionary ..)).trans h₄)⟩
  calc
    P.card^2 ≤ (D*T)^2 := Nat.pow_le_pow_left hm _
    _ ≤ D^2*(q*E.card) := by rw [mul_pow];gcongr
    _ = q*D^2*E.card := by ring
    _ ≤ A*E.card := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem target_power (q K D : ℕ) :
    ∃ k : ℕ, ∀ {P X Y : Finset ℂ} {B T : ℕ} {G : ℕ → Finset ℂ} {s : ℂ → ℂ}
      {E : Finset (ℂ × ℂ)}, X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Y (tickets T G) s →
      LineBound P B → (B+1)^k < T → q*E.card < T^2 := by
  obtain ⟨C,_,h⟩ := target_large q K D
  refine ⟨q*D+C+1+power C,?_⟩
  intro P X Y B T G s E hx hp hg he hgood hl ht
  by_contra! h₀
  obtain ⟨hn,hi⟩ := h hx hp hg he hgood ((Nat.zero_le _).trans_lt ht) h₀
  have hb := line_positive (card_pos.mp (Nat.pos_of_ne_zero fun h =>
    by rw [h,mul_zero] at hn;omega)) hl
  have hh (a : ℕ) : a ≤ (B+1)^a :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply ht.not_ge
  rw [pow_add,pow_add,pow_add,pow_one]
  apply hn.trans
  rcases hi B hl with hi|hi
  · apply (Nat.mul_le_mul_left _ hi).trans
    rw [←mul_assoc]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (hh _) (hh _)) (Nat.le_succ B)).trans
    exact Nat.le_mul_of_pos_right _ (by positivity)
  apply (Nat.mul_le_mul (hh _) (energy_power hl hi)).trans
  exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem packet_grid (q K D : ℕ) :
    ∃ k : ℕ, ∀ {P X Y : Finset ℂ} {B T : ℕ} {G : ℕ → Finset ℂ} {s : ℂ → ℂ}
      {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ × ℂ},
      X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      Set.InjOn p ↑I → (∀ a ∈ I, (p a).1 ∈ X ∧ (p a).2 ∈ P ∧
        ∃ j < T, GoodColumn Y s (G j) (p a).1 (p a).2) →
      LineBound P B → (B+1)^k < T → q*I.card < T^2 := by
  obtain ⟨k,h⟩ := target_power q K D
  refine ⟨k,?_⟩
  intro P X Y B T G s I p hx hp hg hpi he hl ht
  rw [←card_image_of_injOn hpi]
  refine h hx hp hg ?_ (Y:=Y) (s:=s) ?_ hl ht
  · intro w hw
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨(he a ha').1,(he a ha').2.1⟩
  intro w hw
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
  obtain ⟨j,hj,z,hz,hg⟩ := (he a ha').2.2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.1.left,hz.1.right⟩,z,hz,
    mem_biUnion.mpr ⟨j,mem_range.mpr hj,hg⟩⟩

end Directions.BandGap.Lift.Rich
