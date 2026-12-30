module

public import Addenda.Asymptotics.SlopeSum29Scale

/-!
# Actual points every two units in the symmetric set

Add one unit and correct back into Y. Inside the chosen reach this
always advances between one half and three halves of a unit. Rank in
S+Y bounds the physical distances from each point of S.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


theorem walk (h : Approx S Y F C n) (hs : Scale Y F H R g) (hk : 2*i ≤ R) :
    ∃ z ∈ Y, 0 ≤ z ∧ z ≤ 2*(i:ℝ)*g ∧
      ∀ x ∈ S, rank (S+Y) x+i ≤ rank (S+Y) (x+z) := by
  induction i with
  | zero => exact ⟨0,h.zero,le_rfl,by simp,fun _ _ => by simp⟩
  | succ i ih =>
    obtain ⟨z,hz,h₁,h₂,h₃⟩ := ih (by omega)
    have hg := hs.pos
    have hw : z+g ∈ Y-Y := by simpa using sub_mem_sub hz (h.flip _ hs.mem)
    have he : (2:ℝ)*i+1 ≤ R := by exact_mod_cast (show 2*i+1 ≤ R by omega)
    obtain ⟨f,hf,h₄,h₅⟩ := h.correct _ hw
    have hh := hs.small f hf (h₄.trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ z+g)]
      linarith only [h₂,mul_le_mul_of_nonneg_right he hg.le]))
    have h₆ : z < z+g-f := by linarith only [hh,hg,le_abs_self f]
    refine ⟨_,h₅,h₁.trans h₆.le,?_,fun x hx => ?_⟩
    · rw [Nat.cast_succ]
      linarith only [h₂,hh,hg,neg_le_abs f]
    have hv := rank_strict (add_mem_add hx hz) (add_lt_add_right h₆ x)
    exact Nat.succ_le_of_lt ((h₃ x hx).trans_lt hv)

theorem travel (h : Approx S Y F C n) (hs : Scale Y F H R g)
    (hx : x ∈ S) (hk : 2*(i+1) ≤ R)
    (hi : rank (S+Y) y ≤ rank (S+Y) x+i) :
    y-x ≤ 2*((i:ℝ)+1)*g := by
  obtain ⟨z,hz,_,hu,hh⟩ := walk h hs hk
  rw [Nat.cast_succ] at hu
  by_contra! he
  have hl : x+z < y := by linarith only [hu,he]
  have ht := rank_strict (add_mem_add hx hz) hl
  have := hh x hx
  omega

def Slow (S U : Finset ℝ) (L : ℕ) (x : ℝ) : Prop :=
  ∀ (i : ℕ), ∀ y ∈ S, rank S x ≤ rank S y+i → rank S y ≤ rank S x+i →
    rank U x ≤ rank U y+L*i ∧ rank U y ≤ rank U x+L*i

theorem Slow.distance (h : Approx S Y F C n) (hs : Scale Y F H R g)
    (hx : x ∈ S) (hl : Slow S (S+Y) L x) (hy : y ∈ S)
    (hu : rank S x ≤ rank S y+i) (hv : rank S y ≤ rank S x+i) (hr : 2*(L*i+1) ≤ R) :
    |y-x| ≤ 2*((L:ℝ)*i+1)*g := by
  obtain ⟨h₁,h₂⟩ := hl i y hy hu hv
  have ha := travel h hs hx hr h₂
  have hb := travel h hs hy hr h₁
  rw [Nat.cast_mul] at ha hb
  exact abs_le.mpr ⟨by linarith only [hb],ha⟩

theorem Slow.calm (h : Approx S Y F C n) (hs : Scale Y F H R g)
    (hx : x ∈ S) (hl : Slow S (S+Y) L x) (hr : 2*(L*M+1) ≤ R)
    (p : ℕ) : Calm S (2*(L+1)*p) M ((p:ℝ)/g) x := by
  intro i hi y hy hv hu
  by_cases he : i = 0
  · subst i
    have : y = x := rank_inj S hy hx (by omega)
    simp [this]
  have hh := hl.distance h hs hx hy hu hv
    (by have := Nat.mul_le_mul_left L hi; omega)
  have hg := hs.pos
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)/g),div_mul_eq_mul_div,
    div_le_iff₀ hg]
  push_cast
  have hi' := Nat.one_le_cast (α:=ℝ) |>.mpr (show 1 ≤ i by omega)
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_left hi' (show 0 ≤ (p:ℝ)*g by positivity)]

end Directions.SlopeSum
