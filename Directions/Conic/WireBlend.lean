module

public import Directions.Conic.WireWing

/-!
# Exchanging the two projections in the fast growth case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}

def Fits (F G : ℕ → ℝ) := (∀ i, 1 ≤ i → i≤3 → 0<F i) ∧ reach F 3 ≤ reach G 96

def Thin (F : ℕ → ℝ) := (∀ i, 1 ≤ i → i≤7 → F i≤1) ∧ F 7≤1/2

def blend (F G : ℕ → ℝ) (δ : ℝ) (i : ℕ) := (1-δ)*F i+δ*G i

theorem Wing.mix (h : Wing F α) (hg : Wing G α) (h₀ : 0<δ) (h₁ : δ≤1) :
    Wing (blend F G δ) α := by
  refine ⟨(h.law.mult (1-δ)).plus (hg.law.mult δ),?_,?_⟩
  · simp [blend,h.unit,hg.unit]
  exact fun i hi => add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr h₁) (h.pos i hi).le) (mul_pos h₀ (hg.pos _ hi))

theorem Wing.fit (h : Wing F α) (he : reach F 3≤reach G 96) : Fits F G :=
  ⟨fun i _ hi => h.pos i (by omega),he⟩

theorem Wing.shrinks (h : Wing F α) (ha : 3≤α)
    (hd : ∀ i j, i≤j → j≤7 → F j≤F i) : Thin F := by
  have hh (i) (hi : i≤7) := (hd 0 i (Nat.zero_le _) hi).trans_eq h.unit
  refine ⟨fun i _ hi => hh _ hi,?_⟩
  have hs := mul_le_mul_of_nonneg_right ha (h.pos 1 (by decide)).le
  have he := h.law 0 (by decide)
  norm_num [h.unit] at he
  linarith only [he,hs,hd 1 2 (by decide) (by decide),hd 1 7 (by decide) le_rfl]

theorem Wing.fast_fit (h : Wing F α) (hg : Wing G β)
    (hβ : 3≤β) (hα : α≤β) (hf : F 1≤α) (hg' : β≤2*G 1) :
    Fits F G := by
  apply h.fit
  apply le_trans _ (hg.large_reach hβ hg')
  have hu (i) (hi : i≤2) : F (i+1)≤β^10 :=
    (h.below hf hα (by linarith) (by omega : i<96)).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  rw [reach_three]
  have ha : F 1≤β^10 := hu 0 (by decide)
  have hb : F 2≤β^10 := hu 1 (by decide)
  have hc : F 3≤β^10 := hu 2 le_rfl
  linarith only [ha,hb,hc,pow_nonneg (by linarith : 0≤β) 10]

theorem Wing.force_ratio (h : Wing F α) (hc : 3≤α) (h' : F 1≤α)
    (hd : Thin G) (hu : 0<δ) (hv : δ≤1) (hi : 1<blend G F δ 7) :
    1 ≤ 2*δ*α^7 := by
  have hh : F 7 ≤ α^7 := h.below h' le_rfl (by linarith) (by decide : 6<96)
  have hl := mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hv)
  have hr := mul_le_mul_of_nonneg_left hh hu.le
  unfold blend at hi
  linarith only [hi,hl,hr,hu]

theorem Wing.reverse_fit (h : Wing F α) (hc : 3≤α) (h' : α≤2*F 1)
    (hg : Wing G β) (hb : 3≤β) (hba : β≤α) (hg' : β≤2*G 1) (hg'' : G 1≤β)
    (hu : 0<δ) (hv : δ≤1) (hr : 1≤2*δ*α^7) (hd : Thin D) (hp : Wing D β)
    (he : G=blend D H δ) : Fits H F := by
  have hj (i) (hi : 1 ≤ i) (hi' : i≤3) : 0<H i ∧ H i≤2*α^10 := by
    have hlow := hg.grow_lower (by linarith) (by linarith) (by omega : i≤96)
    have hhigh : G i ≤ α^3 := by
      cases i with
      | zero => omega
      | succ i =>
        exact (hg.below hg'' hba (by linarith) (by omega : i<96)).trans
          (pow_le_pow_right₀ (by linarith) hi')
    have he' : G i=(1-δ)*D i+δ*H i := congrFun he i
    constructor
    · apply pos_of_mul_pos_right _ hu.le
      linarith only [he',hlow,hu,
        mul_le_mul_of_nonneg_left (hd.1 _ hi (by omega)) (sub_nonneg.mpr hv)]
    apply le_of_mul_le_mul_left _ hu
    have hb' := mul_le_mul_of_nonneg_right hr (pow_nonneg (by linarith : 0≤α) 3)
    have hz := mul_nonneg (sub_nonneg.mpr hv) (hp.pos i (by omega)).le
    linarith only [hz,hb',he',hhigh]
  refine ⟨fun i hi hi' => (hj i hi hi').1,?_⟩
  rw [reach_three]
  apply le_trans _ (h.large_reach hc h')
  linarith only [(hj 1 le_rfl (by decide)).2,(hj 2 (by decide) (by decide)).2,
    (hj 3 (by decide) le_rfl).2]

end Wiring

end Directions
