/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichTarget
public import Frontier.Flows.RichPhysical

/-!
# Few five-direction sightings ending in any pairwise-crossing set
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

open Sift Escape28.Clock LineBound

variable {q T D : ℕ}

theorem target_tickets (q K D : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P X Y : Finset ℂ} {B T : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      LineBound P B → q*D*C*B < T → q*D*LineBound.limit 2 C < T →
      Free P (tests C) → X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Y (tickets T G) s → q*E.card < T^2 := by
  let A := q*D^2 + q*D*K^5
  obtain ⟨C,hc,h⟩ := target_frames A
  refine ⟨C,hc,?_⟩
  intro P X Y B T G s E hp hn ht hf hx hm hg he hgood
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
  have h₂ : LineBound.limit 2 C < P.card :=
    lt_of_mul_lt_mul_left (ht.trans_le hP) (Nat.zero_le _)
  have h₃ : X.card ≤ A*P.card := by
    apply (hx.trans (Nat.mul_le_mul_left D hP)).trans
    rw [show D*(q*D*P.card) = q*D^2*P.card by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have h₄ : (tickets T G).card ≤ A*P.card := by
    apply ((tickets_card hg).trans (Nat.mul_le_mul_right _ hP)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  apply (h hp h₁ h₂ hf h₃ h₄ he hgood).not_ge
  calc
    P.card^2 ≤ (D*T)^2 := Nat.pow_le_pow_left hm _
    _ ≤ D^2*(q*E.card) := by rw [mul_pow];gcongr
    _ = q*D^2*E.card := by ring
    _ ≤ A*E.card := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem TightClasses.target_grid {R : Relation} (ht : TightClasses R) (q K D : ℕ) :
    ∃ C : ℕ, ∀ᶠ T in atTop, ∀ {Q : ℤ → ℂ} {S : Finset ℤ} {X Y : Finset ℂ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {I : Finset (ℕ × ℕ)} {p : ℕ × ℕ → ℂ × ℂ},
      S ⊆ Tail.axis (D*T) → Set.InjOn Q ↑S → Trace R S Q → Free (S.image Q) (tests C) →
      X.card ≤ (2*D+1)*T → (∀ i < T, (G i).card ≤ K) → (∀ a ∈ I, a.1 < T) →
      Set.InjOn p ↑I → (∀ a ∈ I, (p a).1 ∈ X ∧ (p a).2 ∈ S.image Q ∧
        GoodColumn Y s (G a.1) (p a).1 (p a).2) → q*I.card < T^2 := by
  let A := 2*D+1
  obtain ⟨C,_,h⟩ := target_tickets q K A
  let b := q*A*C*(D+1)
  refine ⟨C,?_⟩
  have h' := (grows (Nat.succ_pos D)).eventually (ht.lines b)
  filter_upwards [h',eventually_gt_atTop (q*A*LineBound.limit 2 C),eventually_ge_atTop 1]
    with T hline hh hT Q S X Y G s I p hS hi hr hf hx hg ha hpi he
  have hs : S ⊆ Tail.axis ((D+1)*T) := hS.trans (axis_sub (by rw [add_mul];omega))
  have hn : q*A*C*((D+1)*T/(b+1)) < T := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (b+1))
    have hu := Nat.mul_le_mul_left (q*A*C) (Nat.mul_div_le ((D+1)*T) (b+1))
    rw [mul_left_comm,←mul_assoc (q*A*C)] at hu
    exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hT)
  have hp : (S.image Q).card ≤ A*T := by
    apply (card_image_le.trans (card_le_card hS)).trans
    rw [Tail.size_axis]
    unfold A
    rw [add_mul,one_mul,mul_assoc]
    omega
  rw [←card_image_of_injOn hpi]
  apply h (hline hs hi hr) hn hh hf hx hp hg (Y:=Y) (s:=s)
  · intro w hw
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨(he a ha').1,(he a ha').2.1⟩
  intro w hw
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
  obtain ⟨z,hz,hg⟩ := (he a ha').2.2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.1.left,hz.1.right⟩,z,hz,
    mem_biUnion.mpr ⟨a.1,mem_range.mpr (ha a ha'),hg⟩⟩

end Directions.BandGap.Lift.Rich
