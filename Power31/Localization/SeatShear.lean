/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatArms

/-!
# Vertical separation by one common shear
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ : ℝ}

variable {p₀ : ℂ → ℝ} {w₀ : ℝ}

structure Shear (P : Finset ℂ) (F : Finset (ℂ × ℂ)) (t : ℕ) (w₀ : ℝ) (p₀ : ℂ → ℝ) : Prop where
  positive : 0 < w₀
  upper : ∀ e ∈ F, 2*w₀ ≤ p₀ e.1
  lower : ∀ e ∈ F, 0 ≤ p₀ e.2 ∧ p₀ e.2 ≤ w₀
  signed : (∀ x y, p₀ x-p₀ y=Angles.row P t x-Angles.row P t y) ∨
    (∀ x y, p₀ x-p₀ y=Angles.row P t y-Angles.row P t x)

theorem Shear.mono (h : Shear P F t w₀ p₀) (hs : G ⊆ F) : Shear P G t w₀ p₀ :=
  ⟨h.positive,fun _ hh => h.upper _ (hs hh),fun _ hh => h.lower _ (hs hh),h.signed⟩

theorem high_family (hd : P.card ≤ d*Y.card) (hs : P.card ≤ C*s)
    (hy : ∀ y ∈ Y, 0 ≤ p₀ y ∧ p₀ y ≤ w₀ ∧
      ∃ U : Finset ℂ, s ≤ U.card ∧ ∀ x ∈ U, (x,y) ∈ E ∧ 2*w₀ ≤ p₀ x) :
    ∃ F ⊆ E, Dense P (C*d) F ∧ ∀ e ∈ F, 2*w₀ ≤ p₀ e.1 ∧ 0 ≤ p₀ e.2 ∧ p₀ e.2 ≤ w₀ := by
  let F := E.filter fun e => 2*w₀ ≤ p₀ e.1 ∧ 0 ≤ p₀ e.2 ∧ p₀ e.2 ≤ w₀
  have h₁ (y) (h : y ∈ Y) : s ≤ (F.filter fun e => e.2=y).card := by
    obtain ⟨h₂,h₃,U,hu,h₄⟩ := hy y h
    apply hu.trans
    apply card_le_card_of_injOn (fun x => (x,y))
    · intro x hx
      obtain ⟨hx',hx''⟩ := h₄ _ hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx',hx'',h₂,h₃⟩,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).1
  have h₂ := sum_le_sum h₁
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul] at h₂
  have h₃ : Y.card*s ≤ F.card := h₂.trans (card_filter_le ..)
  refine ⟨F,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  calc
    P.card^2 ≤ d*Y.card*(C*s) := by rw [sq];exact Nat.mul_le_mul hd hs
    _ = C*d*(Y.card*s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₃

def verticalCost (C d : ℕ) := C*(2*(C*(C*d)))

theorem common_heights (hp : 0 < P.card) (hn : P.card ≤ d*Y.card)
    (hs : P.card ≤ C*s)
    (ha : ∀ y ∈ Y, 2*s ≤ (arm P E (Angles.row P t) y).card ∧
                    2*s ≤ (arm P E (-(Angles.row P t)) y).card) :
    ∃ F ⊆ E, Dense P (verticalCost C d) F ∧ ∃ w₀ p₀, Shear P F t w₀ p₀ := by
  let p := Angles.row P t
  obtain ⟨a,U,hU,hu,h₁⟩ := choose_cut hp hn hs (fun _ h => (ha _ h).1)
  obtain ⟨b,V,hV,hv,h₂⟩ := choose_cut hp hu hs (fun _ h => (ha _ (hU h)).2)
  obtain ⟨Z,hZ,hz,hz'⟩ := choose_half (A:=V) (fun y => 2*p y ≤ p a+p b)
  have hd : P.card ≤ 2*(C*(C*d))*Z.card := by
    rw [mul_comm 2,mul_assoc]
    exact hv.trans (Nat.mul_le_mul_left _ hz)
  have h₃ (y) (hy : y ∈ Z) : p a < p y ∧ p y < p b := by
    have hh : -p b < -p y := (h₂ _ (hZ hy)).1
    exact ⟨(h₁ _ (hV (hZ hy))).1,neg_lt_neg_iff.mp hh⟩
  obtain ⟨z,hz₀⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hd))
  have h₀ := (h₃ _ hz₀).1.trans (h₃ _ hz₀).2
  let w₀ := (p b-p a)/2
  have hw : 0 < w₀ := half_pos (sub_pos.mpr h₀)
  rcases hz' with hl|hr
  · have haux (y) (hy : y ∈ Z) : 0 ≤ p y-p a ∧ p y-p a ≤ w₀ ∧
        ∃ U : Finset ℂ, s ≤ U.card ∧ ∀ x ∈ U, (x,y) ∈ E ∧ 2*w₀ ≤ p x-p a := by
      have h := (h₂ _ (hZ hy)).2
      refine ⟨(sub_pos.mpr (h₃ y hy).1).le,by unfold w₀;linarith only [hl y hy],_,h,?_⟩
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have hh : -p x ≤ -p b := hx'
      exact ⟨(mem_filter.mp hx).2.1,by unfold w₀;linarith only [hh]⟩
    obtain ⟨F,hf,hF,hh⟩ := high_family (p₀:=fun x => p x-p a) hd hs haux
    exact ⟨F,hf,hF,w₀,fun x => p x-p a,hw,fun _ h => (hh _ h).1,fun _ h => (hh _ h).2,
      Or.inl fun x y => by unfold p;ring⟩
  have haux (y) (hy : y ∈ Z) : 0 ≤ p b-p y ∧ p b-p y ≤ w₀ ∧
      ∃ U : Finset ℂ, s ≤ U.card ∧ ∀ x ∈ U, (x,y) ∈ E ∧ 2*w₀ ≤ p b-p x := by
    have h := (h₁ _ (hV (hZ hy))).2
    refine ⟨(sub_pos.mpr (h₃ y hy).2).le,by unfold w₀;linarith only [hr y hy],_,h,?_⟩
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hh : p x ≤ p a := hx'
    exact ⟨(mem_filter.mp hx).2.1,by unfold w₀;linarith only [hh]⟩
  obtain ⟨F,hf,hF,hh⟩ := high_family (p₀:=fun x => p b-p x) hd hs haux
  exact ⟨F,hf,hF,w₀,fun x => p b-p x,hw,fun _ h => (hh _ h).1,fun _ h => (hh _ h).2,
    Or.inr fun x y => by unfold p;ring⟩

def verticalPay (D K d : ℕ) := verticalCost (2*(16*d)) (shearPay D K d)

theorem height_selection (hc : Rank.Projection.Clean P) (he : Narrow P E K z r₀)
    (hd : Dense P d E) (hn : 16*d*K ≤ P.card) (hd' : 0 < d) (hk : 0 < K)
    (hD : (lines P).card ≤ D*P.card) :
    ∃ F ⊆ E, Dense P (verticalPay D K d) F ∧ ∃ t w₀ p₀, Shear P F t w₀ p₀ := by
  have hp := (show 0 < 16*d*K by positivity).trans_le hn
  obtain ⟨s,_,hs,t,Y,hY,hh⟩ := hub hc he.short hd hn hd' hk hD
  have h₁ (y) (hy : y ∈ Y) : 2*s ≤ (arm P E (Angles.row P t) y).card ∧
      2*s ≤ (arm P E (-(Angles.row P t)) y).card := by
    obtain ⟨e,he',rfl,rfl,hpl⟩ := hh _ hy
    exact arms he he' hpl
  obtain ⟨F,hf,hF,h⟩ := common_heights hp hY hs h₁
  exact ⟨F,hf,hF,t,h⟩

end Directions.BandGap.Lift.TwoObserver.Selection
