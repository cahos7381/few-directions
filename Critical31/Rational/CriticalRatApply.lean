/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalRatSearch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Reading the third and fourth letters off a verified finite search. -/

namespace IndexedSpokes

namespace RatWindow


variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {f : ℕ → V} {i m n : ℕ}
  {x : ℂ} {a : V} {S : List (V × V)} {p : Plan}


variable {a₀ r₀ a₁ : ℝ} {z u : V}

def V.eval (v : V) : ℂ := ⟨v.x/(v.d:ℝ),v.y/(v.d:ℝ)⟩

theorem V.At.eval_eq (h : a.At x) : a.eval = x := by
  apply Complex.ext
  · exact (div_eq_iff h.nd).mpr (h.real.trans (mul_comm _ _))
  exact (div_eq_iff h.nd).mpr (h.imag.trans (mul_comm _ _))

theorem initial_fits (W : C.SingleWindow l w)
    (h₀ : C.Rec l a₀ r₀) (h₁ : C.Rec (l+1) a₁ 1)
    (hz : z.At ⟨-r₀,a₀⟩) (hu : u.At ⟨-a₁*r₀,a₁*a₀-1⟩)
    (hn : a₀-r₀ ≠ 1) :
    Fits w (initial z u) 4 ∧ Directions.turn (w 0) (w 1) (w 2) ≠ 0 := by
  have hw := (W.rec_iff 0 a₀ r₀).mp (by simpa using h₀)
  have hy := (W.rec_iff 1 a₁ 1).mp (by simpa using h₁)
  have he : w 2 = ⟨-r₀,a₀⟩ := by
    change w 2 = a₀ • w 1 - r₀ • w 0 at hw
    rw [hw,W.first,W.second]
    apply Complex.ext <;> simp
  have he' : w 3 = ⟨-a₁*r₀,a₁*a₀-1⟩ := by
    change w 3 = a₁ • w 2 - (1:ℝ) • w 1 at hy
    rw [hy,W.second,he]
    apply Complex.ext <;>
      simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
        Complex.I_re,Complex.I_im] <;> ring
  constructor
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl
    · rw [W.first]
      constructor <;> norm_num [initial]
    · rw [W.second]
      constructor <;> norm_num [initial]
    · rw [he];exact hz
    rw [he'];exact hu
  rw [W.first,W.second,he]
  intro hc
  simp only [Directions.turn,det,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im] at hc
  exact hn (by linarith)

theorem verified (H : C.SingleContext) (h₀ : C.Rec l a₀ r₀) (h₁ : C.Rec (l+1) a₁ 1)
    (hv : verify S 6 (initial z u) 4 p = true)
    (hz : z.At ⟨-r₀,a₀⟩) (hu : u.At ⟨-a₁*r₀,a₁*a₀-1⟩)
    (hn : a₀-r₀ ≠ 1) :
    ∃ t ∈ S, ∀ (a r b s : ℝ),
      t.1.eval = a • u.eval - r • z.eval →
      t.2.eval = b • t.1.eval - s • u.eval →
      C.Rec (l+2) a r ∧ C.Rec (l+3) b s := by
  obtain ⟨w,W⟩ := H.windows l
  obtain ⟨hf,ht⟩ := initial_fits W h₀ h₁ hz hu hn
  obtain ⟨t,hm,h₄,h₅⟩ := verify_sound W ht hf hv
  refine ⟨t,hm,?_⟩
  intro a r b s he he'
  have h₂ : z.eval = w 2 := (hf 2 (by decide)).eval_eq
  have h₃ : u.eval = w 3 := (hf 3 (by decide)).eval_eq
  rw [h₄.eval_eq,h₂,h₃] at he
  rw [h₅.eval_eq,h₄.eval_eq,h₃] at he'
  exact ⟨(W.rec_iff 2 a r).mpr he,(W.rec_iff 3 b s).mpr he'⟩

end RatWindow

end IndexedSpokes

end Directions.Critical
