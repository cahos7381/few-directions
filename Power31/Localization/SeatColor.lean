/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatShear

/-!
# Dyadic selection in sheared height and horizontal distance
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
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

def unitOf (i : ℤ) : ℝ := (2:ℝ)^i

def dyad (x : ℝ) : ℤ :=
  if h : 0 < x then (exists_mem_Ico_zpow h (by norm_num : (1:ℝ)<2)).choose else 0

theorem unit_pos (i : ℤ) : 0 < unitOf i := by unfold unitOf; positivity

theorem dyad_bounds {x : ℝ} (hx : 0 < x) :
    unitOf (dyad x) ≤ x ∧ x < 2*unitOf (dyad x) := by
  obtain ⟨h₁,h₂⟩ := (exists_mem_Ico_zpow hx (by norm_num : (1:ℝ)<2)).choose_spec
  rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one,mul_comm] at h₂
  rw [dyad,dite_eq_left hx]
  exact ⟨h₁,h₂⟩

theorem unit_gap {a b : ℤ} (hc : a%8=b%8) (h : a < b) :
    256*unitOf a ≤ unitOf b := by
  have hh : a+8 ≤ b := by omega
  have h₁ := zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) hh
  rw [zpow_add₀ (by norm_num : (2:ℝ)≠0)] at h₁
  norm_num at h₁
  rw [mul_comm]
  exact h₁

theorem dyad_equal {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : dyad x%8 = dyad y%8) (ha : x ≤ 2*y) (hb : y ≤ 2*x) : dyad x = dyad y := by
  obtain ⟨h₁,h₂⟩ := dyad_bounds hx
  obtain ⟨h₃,h₄⟩ := dyad_bounds hy
  rcases lt_trichotomy (dyad x) (dyad y) with h|h|h
  · linarith only [unit_gap hc h,h₂,h₃,hb,hx]
  · exact h
  linarith only [unit_gap hc.symm h,h₁,h₄,ha,hy]

def tint (p₀ : ℂ → ℝ) (z : ℂ) (e : ℂ × ℂ) :=
  ((dyad (p₀ e.1)%8).toNat,(dyad (horizontal z e.2)%8).toNat)

structure Colored (F : Finset (ℂ × ℂ)) (p₀ : ℂ → ℝ) (z : ℂ) : Prop where
  heights : ∀ x ∈ lhs F, ∀ u ∈ lhs F, dyad (p₀ x)%8=dyad (p₀ u)%8
  lengths : ∀ y ∈ rhs F, ∀ v ∈ rhs F, dyad (horizontal z y)%8=dyad (horizontal z v)%8

theorem colored (hd : Dense P d E) (p₀ : ℂ → ℝ) (z : ℂ) :
    ∃ F ⊆ E, Dense P (d*64) F ∧ Colored F p₀ z := by
  let A := Finset.range 8 ×ˢ Finset.range 8
  have ha : A.Nonempty := ⟨(0,0),mem_product.mpr
    ⟨mem_range.mpr (by decide),mem_range.mpr (by decide)⟩⟩
  obtain ⟨a,_,h⟩ := peak (A:=E) ha (tint p₀ z)
    (fun e _ => mem_product.mpr ⟨mem_range.mpr (by dsimp [tint];omega),
      mem_range.mpr (by dsimp [tint];omega)⟩)
  have hA : A.card=64 := by unfold A;rw [card_product,card_range]
  let F := E.filter fun e => tint p₀ z e=a
  have hh (e) (he : e ∈ F) (f) (hf : f ∈ F) : tint p₀ z e=tint p₀ z f :=
    (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  refine ⟨F,filter_subset _ _,?_,?_,?_⟩
  · rw [hA] at h
    unfold Dense
    rw [mul_assoc]
    exact hd.trans (Nat.mul_le_mul_left _ h)
  · intro x hx u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
    have h₁ := (Prod.mk.inj (hh _ he _ hf)).1
    omega
  intro y hy v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
  have h₁ := (Prod.mk.inj (hh _ he _ hf)).2
  omega

end Directions.BandGap.Lift.TwoObserver.Selection
