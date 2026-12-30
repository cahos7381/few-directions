module

public import Addenda.Asymptotics.Focus29View

/-!
# A separate scale for each block

A common scale is needed within a single cover only. The family may
therefore be analyzed using very different units in adjacent blocks.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

def label (P : Finset ℂ) (e : ℂ × ℂ) := tick P e.1 e.2

theorem at_block (he : e ∈ slice P E L b) : label P e / L = b := by
  have hh := (mem_filter.mp (mem_inter.mp he).2).2
  exact Nat.div_eq_of_lt_le hh.1 hh.2

theorem thin_varying (hp : Wiring.Regular P) (hb : 0 < B)
    (he : ∀ e ∈ E, Marked P B A L T k (v (label P e/L)) e) :
    ∃ F ⊆ E, E.card ≤ (cap A+1)*F.card ∧
      ∀ b, Safe P B T (b*L) ((b+1)*L) (slice P F L b) := by
  have hh (b : ℕ) := color_block (E:=slice P E L b) (i:=b*L) (j:=(b+1)*L)
    (A:=A) (T:=T) (k:=k) (μ:=v b) hp hb (show (b+1)*L ≤ b*L+L by rw [add_mul,one_mul])
    (fun e h => ⟨by rw [← at_block h]; exact he _ (mem_inter.mp h).1,
      (mem_filter.mp (mem_inter.mp h).2).2⟩)
  choose c hc using hh
  let g (e : ℂ × ℂ) := c (tick P e.1 e.2/L) e.1
  obtain ⟨F,hF,hw,hg⟩ := large_color E g
  refine ⟨F,hF,hw,?_⟩
  intro b e h₁ f h₂ hn
  obtain ⟨he₁,he₂⟩ := mem_inter.mp h₁
  obtain ⟨hf₁,hf₂⟩ := mem_inter.mp h₂
  have hu := (mem_filter.mp he₂).2
  have hv := (mem_filter.mp hf₂).2
  apply hc b e (mem_inter.mpr ⟨hF he₁,he₂⟩) f (mem_inter.mpr ⟨hF hf₁,hf₂⟩) hn
  have hg' := hg e he₁ f hf₁
  unfold g at hg'
  rwa [Nat.div_eq_of_lt_le hu.1 hu.2,Nat.div_eq_of_lt_le hv.1 hv.2] at hg'

theorem varying_sparse (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q)  (hC : 0 < C) (A k : ℕ) :
    ∃ L N, 0 < L ∧ ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (v : ℕ → ℝ) (E : Finset (ℂ × ℂ)), (∀ f ∈ E, Marked P B A L (C*L) k (v (label P f/L)) f) →
        q*E.card < P.card^2 := by
  obtain ⟨L,N,hL,h⟩ := one_sparse hd (show 0 < q*(cap A+1) by positivity) (price B A*k)
  refine ⟨L,N,hL,fun P hp hP hn hm hc v E he => ?_⟩
  obtain ⟨F,hF,hw,hf⟩ := thin_varying hp hb he
  apply lt_of_le_of_lt (Nat.mul_le_mul_left q hw)
  rw [← mul_assoc]
  apply h P hp hn hm hc F (fun f hx => (he f (hF hx)).long.mem)
  intro b
  apply Burst.tile_cover (L := L) (T := C*L) (μ := v b) hp hb hP
    (by rw [Nat.add_mul,one_mul]) (by positivity) _ (hf b)
  intro e he'
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he'
  exact ⟨by rw [← at_block he']; exact he _ (hF h₁),(mem_filter.mp h₂).2⟩

end Directions.BandGap.Escape28.Clock.Focus
