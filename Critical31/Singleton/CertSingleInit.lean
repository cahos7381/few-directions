/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Singleton.CertSingleStep

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Single

open IndexedSpokes

def plug (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a + t * plug t l

theorem atPlug (t : ℝ) (l : List ℤ) : (Poly.coeffs l).At t (plug t l) := by
  induction l with
  | nil => exact Poly.at0 _
  | cons a l ih => exact (Poly.atInt _ _).add ((Poly.atX _).mul ih)

theorem make {e : V.Lit} {t : ℝ} {z : ℂ} (h : plug t e.d ≠ 0)
    (hx : plug t e.x = plug t e.d * z.re)
    (hy : plug t e.y = plug t e.d * z.im) : e.val.At t z :=
  ⟨_,atPlug _ e.d,h,hx ▸ atPlug t e.x,hy ▸ atPlug t e.y⟩

def east : V.Lit := ⟨[1],[],[1]⟩
def north : V.Lit := ⟨[],[1],[1]⟩

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}

theorem first_pair (H : C.SingleWindow l w) {z u : V.Lit} (a : z.val.At t (w 2))
    (b : u.val.At t (w 3)) :
    Fits w t (atIndex [east,north,z,u]) [east,north,z,u].length := by
  intro i hi
  change i < 4 at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · rw [H.first]
    change east.val.At _ _
    apply make <;> simp [plug,east]
  · rw [H.second]
    change north.val.At _ _
    apply make <;> simp [plug,north]
  · exact a
  exact b

theorem initial (H : C.SingleWindow l w) {a r c : ℝ} (ha : C.Rec l a r) (hb : C.Rec (l+1) c 1) :
    w 2 = a • Complex.I - r • (1:ℂ) ∧ w 3 = c • w 2 - Complex.I := by
  have h := (H.rec_iff 0 a r).mp (by simpa using ha)
  have k := (H.rec_iff 1 c 1).mp (by simpa using hb)
  simp only [Nat.zero_add,H.first,H.second] at h
  rw [H.second,one_smul] at k
  exact ⟨h,k⟩

theorem neBA (H : C.SingleWindow l w) {k c : ℝ} (h : C.BA l k c) (hk : 0 < k) :
    turn (w 0) (w 1) (w 2) ≠ 0 := by
  rw [H.first,H.second,(initial H h.1 h.2).1]
  simp [turn,det]
  intro he
  linarith [inv_pos.mpr hk]

theorem neAA (H : C.SingleWindow l w) (h : C.AA l (2+t) 1) (ht : 0 < t) :
    turn (w 0) (w 1) (w 2) ≠ 0 := by
  rw [H.first,H.second,(initial H h.1 h.2).1]
  simp [turn,det]
  linarith

theorem pair2 {e : V.Lit} {z : ℂ} {a r : ℝ} (hz : z = a • Complex.I - r • (1:ℂ))
    (hp : plug t e.d ≠ 0) (hx : plug t e.x = plug t e.d * (-r))
    (hy : plug t e.y = plug t e.d * a) : e.val.At t z := by
  refine make hp ?_ ?_
  · rw [hz,Complex.sub_re,Complex.smul_re,Complex.smul_re,Complex.I_re,Complex.one_re,
      smul_eq_mul,smul_eq_mul,mul_zero,mul_one,zero_sub]
    exact hx
  rw [hz,Complex.sub_im,Complex.smul_im,Complex.smul_im,Complex.I_im,Complex.one_im,
    smul_eq_mul,smul_eq_mul,mul_zero,mul_one,sub_zero]
  exact hy

theorem pair3 {e : V.Lit} {z : ℂ} {a r c : ℝ}
    (hz : z = c • (a • Complex.I - r • (1:ℂ)) - Complex.I)
    (hp : plug t e.d ≠ 0) (hx : plug t e.x = plug t e.d * (c*(-r)))
    (hy : plug t e.y = plug t e.d * (c*a-1)) : e.val.At t z := by
  refine make hp ?_ ?_
  · simp only [hz,Complex.sub_re,Complex.smul_re,Complex.I_re,Complex.one_re,
      smul_eq_mul,mul_zero,mul_one,zero_sub,sub_zero]
    exact hx
  simp only [hz,Complex.sub_im,Complex.smul_im,Complex.I_im,Complex.one_im,
    smul_eq_mul,mul_zero,mul_one,sub_zero]
  exact hy

end Single

end Cert

end Directions.Critical
