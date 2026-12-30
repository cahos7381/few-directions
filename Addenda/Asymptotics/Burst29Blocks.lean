module

public import Addenda.Asymptotics.Burst29Fan

/-!
# Keeping one color in each rank block

Conflicts are defined on left endpoints, regardless of how many edges
they carry. The same color is selected across all blocks, but each block
has its own coloring.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {B D H A L R T k q n M K i j : ℕ}

structure Marked (P : Finset ℂ) (B A L T k : ℕ) (μ : ℝ) (e : ℂ × ℂ) : Prop where
  long : Long P B e
  count : CountAt (slopeSet P) A μ (angle e) 1 ∧
    CountAt (slopeSet P) A μ (angle e) (radius B T)
  inside : Within P L T μ (angle e)
  crowded : T < k*(box P B T μ e).card

def Safe (P : Finset ℂ) (B T i j : ℕ) (E : Finset (ℂ × ℂ)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.1 → ¬conflict P B T i j e.1 f.1

theorem color_block (hp : Wiring.Regular P) (hb : 0 < B) (hl : j ≤ i+L)
    (h : ∀ e ∈ E, Marked P B A L T k μ e ∧ During P i j e) :
    ∃ c : ℂ → Fin (cap A+1), ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.1 → c e.1 = c f.1 →
      ¬conflict P B T i j e.1 f.1 := by
  let V := E.image Prod.fst
  have hv : V ⊆ P := image_subset_iff.mpr fun e he => (h e he).1.long.fst
  have hs (x y) : conflict P B T i j x y → conflict P B T i j y x := by
    unfold conflict
    rw [abs_sub_comm y.re,tick_symm P x y]
    exact id
  have hh (x) (hx : x ∈ V) : (V.filter (conflict P B T i j x)).card ≤ cap A := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hd⟩ := h _ he
    apply near_cap hp hb hr.long hr.count.1 ((filter_subset ..).trans hv)
    exact fun y hy => close hp hb hl hr.long (hv (mem_filter.mp hy).1)
      hr.inside hd (mem_filter.mp hy).2
  obtain ⟨c,hc⟩ := paint _ hs hh
  exact ⟨c,fun e he f hf => hc _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hf)⟩

theorem thin_blocks (hp : Wiring.Regular P) (hb : 0 < B)
    (he : ∀ e ∈ E, Marked P B A L T k μ e) :
    ∃ F ⊆ E, E.card ≤ (cap A+1)*F.card ∧
      ∀ b, Safe P B T (b*L) ((b+1)*L) (slice P F L b) := by
  have hh (b : ℕ) := color_block (E:=slice P E L b) (i:=b*L) (j:=(b+1)*L)
    (A:=A) (T:=T) (k:=k) (μ:=μ) hp hb (show (b+1)*L ≤ b*L+L by rw [add_mul,one_mul])
    (fun _ h => ⟨he _ (mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩)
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

end Directions.BandGap.Escape28.Clock.Burst
