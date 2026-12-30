module

public import Addenda.Asymptotics.Focus29Blocks

/-!
# Choosing units locally

Take the largest proposed scale among the marked directions of each block.
The lower density estimate persists at that scale, and the upper bound
follows by comparing both ranks with the maximizing direction.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

def CountTo (S : Finset ℝ) (A M : ℕ) (μ d : ℝ) : Prop :=
  ∀ R ≤ M+1, CountAt S A μ d R

def Located (P : Finset ℂ) (B A C M : ℕ) (s : (ℂ × ℂ) → ℝ) (e : ℂ × ℂ) : Prop :=
  Long P B e ∧ 0 < s e ∧ CountTo (slopeSet P) A M (s e) (angle e) ∧
    Calm (slopeSet P) C M (s e) (angle e)

def speedAt (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (s : (ℂ × ℂ) → ℝ) (L b : ℕ) : ℝ :=
  let V := E.filter fun e => label P e/L = b
  if h : V.Nonempty then s (V.exists_max_image s h).choose else 0

theorem fastest (he : e ∈ E) :
    ∃ f ∈ E, label P f/L = label P e/L ∧ s e ≤ s f ∧
      speedAt P E s L (label P e/L) = s f := by
  let V := E.filter fun f => label P f/L = label P e/L
  have he' : e ∈ V := mem_filter.mpr ⟨he,rfl⟩
  have hh : V.Nonempty := ⟨e,he'⟩
  let h := V.exists_max_image s hh
  obtain ⟨hx,hu⟩ := h.choose_spec
  obtain ⟨hy,hz⟩ := mem_filter.mp hx
  exact ⟨h.choose,hy,hz,hu e he',by unfold speedAt; dsimp only; rw [dite_eq_left hh]⟩

theorem together {l : ℕ} (hl : 0 < l) (h : i/l = j/l) :
    i ≤ j+l ∧ j ≤ i+l := by
  have hi := Nat.div_add_mod i l
  have hj := Nat.div_add_mod j l
  rw [h] at hi
  have hu := Nat.mod_lt i hl
  have hv := Nat.mod_lt j hl
  omega

def rate (B C : ℕ) := 8*B*C

theorem located (hP : ∀ e ∈ E, Located P B A C M s e) (hb : 0 < B)
    (hl : 0 < L) (hm : 2*L ≤ M) (he : e ∈ E) :
    let u := speedAt P E s L (label P e/L)
    CountTo (slopeSet P) A M u (angle e) ∧ Within P L (rate B C*L) u (angle e) := by
  obtain ⟨f,hf,ht,hs,hr⟩ := fastest (P:=P) (L:=L) (s:=s) he
  obtain ⟨he',hp,hd,_⟩ := hP e he
  obtain ⟨_,_,_,hc⟩ := hP f hf
  dsimp only
  rw [hr]
  constructor
  · intro R hR a ha h
    apply hd R hR a ha
    rw [abs_mul,abs_of_pos hp]
    rw [abs_mul,abs_of_pos (hp.trans_le hs)] at h
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans h
  intro t hu h₁ h₂
  have hh := together hl ht
  change rank (slopeSet P) (angle f) ≤ rank (slopeSet P) (angle e)+L ∧
    rank (slopeSet P) (angle e) ≤ rank (slopeSet P) (angle f)+L at hh
  have h₃ := hc (2*L) hm t hu (by omega) (by omega)
  have h₄ := hc L (by omega) _ he'.direction hh.2 hh.1
  have h₅ := abs_sub_le (s f*t) (s f*angle f) (s f*angle e)
  rw [abs_sub_comm (s f*angle f) (s f*angle e),← mul_sub,← mul_sub,← mul_sub] at h₅
  unfold rate
  push_cast at h₃ ⊢
  have h₆ : (C:ℝ)*L ≤ (B:ℝ)*(C*L:ℝ) :=
    le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hb)
  linarith only [h₃,h₄,h₅,h₆,mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Nat.cast_nonneg (α:=ℝ) L)]

end Directions.BandGap.Escape28.Clock.Focus
