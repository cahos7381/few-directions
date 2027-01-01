/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.MiniCertNext

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Cert.Single.Mini

open IndexedSpokes

/-! Reading off the starting pair from the recurrences of a short window. -/

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}

theorem first_pair (H : C.SingleMini l w) {z u : V.Lit} (a : z.val.At t (w 2))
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

theorem initial (H : C.SingleMini l w) {a r c : ℝ} (ha : C.Rec l a r) (hb : C.Rec (l+1) c 1) :
    w 2 = a • Complex.I - r • (1:ℂ) ∧ w 3 = c • w 2 - Complex.I := by
  have h := (H.rec_iff 0 a r).mp (by simpa using ha)
  have k := (H.rec_iff 1 c 1).mp (by simpa using hb)
  simp only [Nat.zero_add,H.first,H.second] at h
  rw [H.second,one_smul] at k
  exact ⟨h,k⟩

theorem neBA (H : C.SingleMini l w) {k c : ℝ} (h : C.BA l k c) (hk : 0 < k) :
    turn (w 0) (w 1) (w 2) ≠ 0 := by
  rw [H.first,H.second,(initial H h.1 h.2).1]
  simp [turn,det]
  intro he
  linarith [inv_pos.mpr hk]

theorem neAA (H : C.SingleMini l w) (h : C.AA l (2+t) 1) (ht : 0 < t) :
    turn (w 0) (w 1) (w 2) ≠ 0 := by
  rw [H.first,H.second,(initial H h.1 h.2).1]
  simp [turn,det]
  linarith

end Cert.Single.Mini

end Directions.Critical
