/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichStar

/-!
# Affine rigidity for rows allowing arbitrarily large simultaneous crossings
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

theorem LiftRow.no_stars (h : LiftRow g v u τ z c) (hδ : 0 < δ) (hA : 0 < A) :
    ∀ᶠ m in atTop, ¬Stars v z δ (A*m) (2*m) := by
  obtain ⟨W,C,hW,hc⟩ := h.scope hδ
  let α := 2*A+1
  let K := pairCut α
  let q := α^4
  have hw := mul_pos hW hA
  obtain ⟨B,hB⟩ := h.regular 0 (W*A*K)
  let M := 2*B+1+K
  obtain ⟨L,_,hfew⟩ := configuration_few q W M
  let f := cutoff q W M
  have hf : 0 < f := Nat.succ_pos _
  have hs := h.regular.bounds hW B C f hf
  have hp := h.plots (18*α^2+(L+4*q)) L
  filter_upwards [(grows hA).eventually hc,(grows hw).eventually hB,(grows hA).eventually hs,
    (grows hA).eventually hp,(grows hA).eventually (eventually_ge_atTop (LineBound.limit 2 L)),
    eventually_ge_atTop (K*(2*B+1)),eventually_ge_atTop 1] with m h₁ h₂ h₃ h₄ h₅ h₆ hm hstar
  obtain ⟨Q,F,J,hi,hr,hb,hj,hfree⟩ := h₄
  let n := A*m
  let N := W*n
  let P := (Tail.axis n).image Q
  have hP : P.card = 2*n+1 := by
    rw [show P = _ from rfl,card_image_of_injOn hi,Tail.size_axis]
  have h₇ : K*(unusual τ c 0 B N).card ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hw
    simp only [mul_assoc] at h₂ ⊢
    exact h₂.le
  have hcount : 2*n+1 ≤ α*m := by
    unfold α n
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hrare : (rare (Tail.axis n) Q K m).card < m := by
    apply rare_small hi hb (A:=α)
    · rw [Tail.size_axis]
      rw [add_mul] at hj
      omega
    rw [Tail.size_axis]
    exact hcount
  have hpass : Bridge g v u τ z c δ n N B C (n/f) Q F :=
    ⟨h,hδ,h₁,hi,hr,h₃⟩
  obtain ⟨D,hD,hconfig,hlight⟩ := hpass.extract hstar hrare h₇ h₆
  have hmenu : ∀ p ∈ Incidence.dictionary τ c B C N, (menu τ c B C N F p).card ≤ M :=
    fun _ hp => (menu_size hp).trans (Nat.le_add_right ..)
  have hdict : (Incidence.dictionary τ c B C N).card ≤ W*P.card := by
    rw [hP]
    apply (dict_size ..).trans
    unfold N
    rw [mul_add,mul_one,mul_left_comm W 2]
    omega
  have hj' : (L+4*q)*J < P.card := by
    rw [hP]
    rw [add_mul (18*α^2)] at hj
    exact lt_of_le_of_lt (Nat.le_add_left ..) hj
  have hl : LineBound.limit 2 L < P.card := hP ▸ (show LineBound.limit 2 L < 2*n+1 by omega)
  have ha : cutoff q W M * (n/f) ≤ P.card := by rw [hP];exact cap q W M n
  have hlight' : ∀ w ∈ D, light P M w := by
    intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := hlight w hw
    have hh : K ≤ M := Nat.le_add_left ..
    exact ⟨le_trans h₁ hh,le_trans h₂ hh,le_trans h₃ hh⟩
  have hfinal := hfew hb hj' hl hfree hmenu hdict ha hconfig hlight'
  apply hfinal.not_ge
  rw [hP]
  exact (Incidence.power A hm).trans (Nat.mul_le_mul_left q hD)

theorem LiftRow.straight (h : LiftRow g v u τ z c) (hr : Returns (marks v z)) : Straight v z := by
  by_contra hn
  obtain ⟨a,b,d,e,hf⟩ := find_fan h.inj hn
  obtain ⟨δ,hδ,X,hx,U,hu,Y,hy,Z,hz,hs⟩ := hf.neighborhoods
  obtain ⟨k₁,h₁⟩ := many hr hx
  obtain ⟨k₂,h₂⟩ := many hr hu
  obtain ⟨k₃,h₃⟩ := many hr hy
  obtain ⟨k₄,h₄⟩ := many hr hz
  let A := 1+k₁+k₂+k₃+k₄
  have ha : 0 < A := by unfold A;omega
  have hm := (grows (show 0 < 2 by decide)).eventually
    ((h₁ A ha (by unfold A;omega)).and ((h₂ A ha (by unfold A;omega)).and
    ((h₃ A ha (by unfold A;omega)).and (h₄ A ha (by unfold A;omega)))))
  obtain ⟨m,he,hx',hu',hy',hz'⟩ := ((h.no_stars hδ (mul_pos ha (show 0 < 2 by decide))).and hm).exists
  rw [mul_assoc] at he
  apply he
  refine ⟨_,_,_,_,hx',hu',hy',hz',?_⟩
  intro i hi j hj k hk l hl
  exact hs _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 _ (mem_filter.mp hk).2 _
    (mem_filter.mp hl).2

end Directions.BandGap.Lift.Rich
