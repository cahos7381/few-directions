module

public import Lift30.Background.Rigidity.Escape28Observer

/-!
# Intersecting neighborhoods in one block have cheap covers
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {e f g : ℂ × ℂ} {x y z : ℂ} {μ d : ℝ}
    {B L R T i j : ℕ}

def box (P : Finset ℂ) (B T : ℕ) (μ : ℝ) (e : ℂ × ℂ) :=
  P.filter fun p => |p.re-e.1.re| < width B T ∧
    |readout μ (angle e) p-readout μ (angle e) e.1| < (T:ℝ)

def Touch (P : Finset ℂ) (B T : ℕ) (μ : ℝ) (e f : ℂ × ℂ) : Prop :=
  ∃ z ∈ box P B T μ e, z ∈ box P B T μ f

def During (P : Finset ℂ) (i j : ℕ) (e : ℂ × ℂ) :=
  i ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 < j

theorem During.bound (he : During P i j e) (hf : During P i j f) (hl : j ≤ i+L)
    (hw : Window (slopeSet P) L T R μ (angle e)) (h : angle f ∈ slopeSet P) :
    |μ*(angle f-angle e)| ≤ T := by
  have h₁ : i ≤ rank (slopeSet P) (angle e) ∧ rank (slopeSet P) (angle e) < j := he
  have h₂ : i ≤ rank (slopeSet P) (angle f) ∧ rank (slopeSet P) (angle f) < j := hf
  exact hw.block _ h (by omega) (by omega)

theorem Touch.left (h : Touch P B T μ e f) : |f.1.re-e.1.re| ≤ 2*width B T := by
  obtain ⟨z,he,hf⟩ := h
  have h₁ := (mem_filter.mp he).2.1
  have h₂ := (mem_filter.mp hf).2.1
  rw [abs_sub_comm] at h₂
  linarith only [abs_sub_le f.1.re z.re e.1.re,h₁,h₂]

theorem Touch.close (h : Touch P B T μ e f) (h' : Touch P B T μ e g) :
    |g.1.re-f.1.re| ≤ 4*width B T := by
  have hu := h.left
  rw [abs_sub_comm] at hu
  linarith only [h'.left,hu,abs_sub_le g.1.re e.1.re f.1.re]

theorem Touch.span (h : Touch P B T μ e f) (hb : 0 < B)
    (he : Long P B e) (hf : Long P B f) :
    τ B ≤ |f.1.re-e.2.re| ∧ τ B ≤ |f.2.re-e.1.re| := by
  obtain ⟨hl,hr⟩ := abs_le.mp h.left
  have hw := (width_small hb T).1
  have hu := tau_pos hb
  constructor
  · linarith only [he.span,hr,hw,hu,neg_le_abs (f.1.re-e.2.re)]
  linarith only [hf.span,hl,hw,hu,le_abs_self (f.2.re-e.1.re)]

theorem Touch.vertical (h : Touch P B T μ e f) (hb : 0 < B)
    (hp : Bounded P B) (ht : |μ*(angle f-angle e)| ≤ T)
    (hx : x ∈ P) (hy : readout μ (angle f) x = readout μ (angle f) f.1) :
    |readout μ (angle e) x-readout μ (angle e) e.1| ≤ 4*B*(T:ℝ) := by
  obtain ⟨z,he,hf⟩ := h
  obtain ⟨hz,_,h₁⟩ := mem_filter.mp he
  have h₂ := (mem_filter.mp hf).2.2
  rw [← hy,abs_sub_comm] at h₂
  have h₃ := (abs_sub x.re z.re).trans (add_le_add (hp _ hx).1 (hp _ hz).1)
  have h₄ := mul_le_mul ht h₃ (abs_nonneg _) (Nat.cast_nonneg _)
  have h₅ := abs_sub_le (readout μ (angle e) x) (readout μ (angle e) z)
    (readout μ (angle e) e.1)
  apply h₅.trans
  rw [rotate_sub _ _ _ _ (angle f)]
  apply (add_le_add_left (abs_add_le ..) _).trans
  rw [abs_mul (μ*_)]
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) T)]

theorem ratio_small (hb : 0 < B) (hx : τ B ≤ |x.re-y.re|)
    (hu : |readout μ d x-readout μ d y| ≤ 4*B*(T:ℝ)) :
    x.re ≠ y.re ∧ |readout μ d x-readout μ d y| ≤ (radius B T:ℝ)*|x.re-y.re| := by
  refine ⟨sub_ne_zero.mp (abs_pos.mp ((tau_pos hb).trans_le hx)),hu.trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (radius B T)))
  unfold radius τ
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem side_still (hp : Wiring.Regular P) (hb : 0 < B) (hl : j ≤ i+L)
    (he : Long P B e) (hf : Long P B f)
    (hw : Window (slopeSet P) L T R μ (angle e)) (ha : During P i j e)
    (hv : |f.1.re-e.1.re| ≤ 4*width B T) (hne : e.1 ≠ f.1) :
    ¬ (i ≤ tick P e.1 f.1 ∧ tick P e.1 f.1 < j) := by
  intro hg
  have hm := hp.re_ne hf.fst he.fst hne.symm
  have hs : slope f.1 e.1 ∈ slopeSet P :=
    (Wiring.Edge.mem (i := tick P f.1 e.1) ⟨hf.fst,he.fst,hne.symm,rfl⟩)
  have hd : During P i j (f.1,e.1) := by
    unfold During
    dsimp
    rw [tick_symm]
    exact hg
  have ht : |μ*(slope f.1 e.1-angle e)| ≤ T := ha.bound hd hl hw hs
  obtain ⟨h₁,h₂⟩ := width_small hb T
  apply hne.symm (he.isolated hp hb hw.iso hf.fst (hv.trans h₁) _)
  rw [readout_sub hm,abs_mul]
  exact (mul_le_mul ht hv (abs_nonneg _) (Nat.cast_nonneg _)).trans h₂

end Directions.BandGap.Escape28.Clock
