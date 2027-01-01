/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedReject

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

def init : Table :=
  [[⟨[1],[],[1]⟩,⟨[1,1],[],[1]⟩],[⟨[],[1],[1]⟩]]

variable {m : List ℕ} {w : Window} {t : ℝ} {s : Size}

theorem initial_prefix (h0 : 2 ≤ n m 0) (h1 : n m 1 = 1) (h2 : 3 ≤ m.length) :
    MixedPrefix (counts init) m := by
  change MixedPrefix [2,1] m
  refine ⟨by decide,by simpa using (show 2 ≤ m.length by omega),?_,?_,?_⟩
  · intro i hi
    change i < 2 at hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  · intro i hi
    change i < 2 at hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact h0
    exact h1.ge
  intro i hi hj
  change i+1 < 2 at hj
  omega

theorem initFits (W : MixedWindow m w false) (h0 : 2 ≤ n m 0)
    (he : (w 0 1).re = 1+t) : Fits w t (counts init) (points init) := by
  intro i hi a ha
  change i < 2 at hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · change a < 2 at ha
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · rw [W.first]
      have h := (Poly.at1 t).add ((Poly.atX t).mul (Poly.at0 t))
      rw [mul_zero,add_zero] at h
      refine ⟨1,h,one_ne_zero,?_,?_⟩
      · rw [Complex.one_re,mul_one]
        exact h
      rw [Complex.one_im,mul_zero]
      exact Poly.at0 _
    have h := (Poly.at1 t).add ((Poly.atX t).mul (Poly.at0 t))
    rw [mul_zero,add_zero] at h
    refine ⟨1,h,one_ne_zero,?_,?_⟩
    · rw [he,one_mul]
      have h' := (Poly.at1 t).add ((Poly.atX t).mul h)
      rw [mul_one] at h'
      exact h'
    rw [W.horizontal 1 h0,mul_zero]
    exact Poly.at0 _
  change a < 1 at ha
  rw [show a=0 by omega,W.second]
  have h := (Poly.at1 t).add ((Poly.atX t).mul (Poly.at0 t))
  rw [mul_zero,add_zero] at h
  refine ⟨1,h,one_ne_zero,?_,?_⟩
  · rw [Complex.I_re,mul_zero]
    exact Poly.at0 _
  rw [Complex.I_im,mul_one]
  exact h

theorem radius (s : Size) (bad : Bad s init) (h : 2 ≤ s.initial)
    (W : MixedWindow m w false) (h0 : n m 0 = s.initial) (h1 : n m 1=1)
    (h2 : 3 ≤ m.length) (h3 : s.bound ≤ m.sum) :
    (w 0 1).re=2 ∨ (w 0 1).re=3 := by
  by_contra! hh
  let t := (w 0 1).re-1
  have hk : 2 ≤ n m 0 := h.trans_eq h0.symm
  have he : (w 0 1).re=1+t := (add_sub_cancel ..).symm
  have ht : 0 < t := by
    have hu := W.radii 0 1 (by decide) hk
    rw [W.first,Complex.one_re] at hu
    exact sub_pos.mpr hu
  have hne : t ≠ 1 := by intro h; exact hh.1 (by linarith)
  have hne' : t ≠ 2 := by intro h; exact hh.2 (by linarith)
  exact bad ⟨W,h0,h1,h2,h3,ht,hne,hne'⟩ (initial_prefix hk h1 h2) (initFits W hk he)

end Mixed

end Cert

end Directions.Critical
