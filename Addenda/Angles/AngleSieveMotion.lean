module

public import Addenda.Angles.AngleSieveBracket

/-!
# An explicit primitive line through the equality subspace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

def limited (v : ι → ℤ) (b : ℕ) := ∀ i j k l, |rise v i j k l|≤(b:ℤ)

theorem limited.reduce (hl : limited (c • w) b) (hc : 0<c) : limited w b := by
  intro i j k l
  have h : rise (c • w) i j k l=c*rise w i j k l := by
    simp only [rise,Pi.smul_apply,smul_eq_mul]
    ring
  have h₁ := hl i j k l
  rw [h,abs_mul,abs_of_pos hc] at h₁
  exact (le_mul_of_one_le_left (abs_nonneg _) (show 1≤c by omega)).trans h₁

variable [Fintype ι]

theorem companion (hf : normalized a f) (hh : mobile a f) (hz : onGrid a f M z) :
    ∃ N≤tinyCost (Fintype.card ι),∃ v,weakGrid a f N v ∧ fractions M z≠fractions N v := by
  obtain ⟨g,hg,hc,he⟩ := hh.alt hf (fractions M z)
  obtain ⟨N,hb,v,hv,hd⟩ := different hg hz.1 hz.2.1 he
  exact ⟨N,hb,v,⟨hv.1,hv.2.1,relax.join hc hv.2.2⟩,hd.symm⟩

def slopeCap (n : ℕ) := ceilingSize n*tinyCost n

theorem motion (hf : normalized a f) (hh : mobile a f) :
    ∃ (w : ι → ℤ) (φ : Form ι),φ w=1 ∧ tangent a f w ∧ limited w (slopeCap (Fintype.card ι)) := by
  obtain ⟨M,⟨z,hz⟩,hb⟩ := initial a f
  obtain ⟨N,hn,v,hv,he⟩ := companion hf hh hz
  obtain ⟨c,w,φ,hc,hw,hφ⟩ := content (chord_ne hz.1 hv.1 he)
  have ht := chord_boundary hz hv
  rw [hw] at ht
  refine ⟨w,φ,hφ,ht.reduce hc,limited.reduce (c:=c) ?_ hc⟩
  rw [←hw]
  intro i j k l
  exact (chord_rise hf hz hv i j k l).trans (by exact_mod_cast Nat.mul_le_mul hb hn)

end AngleSieve

end Directions
