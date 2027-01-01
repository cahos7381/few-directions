/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedLocal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Short certificates for rejecting an extra point in a mixed window. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def below (p q : V) : Bool := decide (0 < p.y * q.cross p * q.d)

def missing (m : List ℕ) (f : ℕ → ℕ → V) (k : ℕ) (p : V) : Bool :=
  decide (k+1 < m.length) && below p (f k 0) && p.inside (f (k+1) 0) &&
  (List.range (n m k)).all (fun a =>
    (List.range (n m (k+1))).all (fun b => p.cross (f k a + f (k+1) b) != 0))

def interior (m : List ℕ) (f : ℕ → ℕ → V) (full : Bool) (p : V) : Bool :=
  (full || below p (f 0 (n m 0-1) + f 1 0)) &&
  p.inside (f (m.length-2) 0 + f (m.length-1) (n m (m.length-1)-1))

def area (p q r : V) := (q-p).cross (r-p)

inductive Fail where
  | sum (i a k : ℕ)
  | diff (i a j b k : ℕ)
  | diagonal (i a b : ℕ)
  | four (i : ℕ)

def kill (m : List ℕ) (f : ℕ → ℕ → V) (full : Bool) : Fail → Bool
  | .sum i a k =>
      let j := m.length-1
      decide (i < j ∧ a < n m i) &&
      missing m f k (f i a + f j (n m j-1))
  | .diff i a j b k =>
      let q := f i a - f j b
      decide (i < j ∧ j < m.length ∧ a < n m i ∧ b < n m j) &&
      interior m f full q && missing m f k q
  | .diagonal i a b =>
      decide (i+1 < m.length ∧ a+1 < n m i ∧ b+1 < n m (i+1)) &&
      (f i (a+1)+f (i+1) (b+1)).cross (f i a+f (i+1) b) != 0
  | .four i =>
      decide (i+4 < m.length ∧ (0 < i ∨ full = true) ∧ n m i=1 ∧
        n m (i+1)=1 ∧ n m (i+2)=1 ∧ n m (i+3)=1) &&
      area (f i 0) (f (i+1) 0) (f (i+2) 0) == 0 &&
      area (f (i+1) 0) (f (i+2) 0) (f (i+3) 0) == 0

def Fits (m : List ℕ) (w : ℕ → ℕ → ℂ) (f : ℕ → ℕ → V) :=
  ∀ i a, i < m.length → a < n m i → (f i a).At (w i a)

theorem below_sound (hp : p.At x) (hq : q.At y) (h : below p q = true) :
    0 < x.im * det y x := by
  rw [below,decide_eq_true_eq,←Int.cast_pos (R:=ℝ),Int.cast_mul,Int.cast_mul,
    hq.cross_cast hp,hp.imag] at h
  apply pos_of_mul_pos_left _ (sq_nonneg ((p.d:ℝ)*q.d))
  linarith only [h]

theorem cross_zero_iff (hp : p.At x) (hq : q.At y) : p.cross q = 0 ↔ det x y = 0 := by
  rw [←Int.cast_eq_zero (α:=ℝ),hp.cross_cast hq,mul_eq_zero]
  exact or_iff_right (mul_ne_zero hp.nd hq.nd)

theorem area_zero {r : V} (hp : p.At x) (hq : q.At y) (hr : r.At z)
    (h : area p q r = 0) : Directions.turn x y z = 0 :=
  (cross_zero_iff (hq.sub hp) (hr.sub hp)).mp h

variable (H : MixedFacts m w full) (F : Fits m w f)
include H F

theorem interior_sound (hp : p.At z) (h : interior m f full p = true) :
    mixedInterior m w full z := by
  have hs := H.two
  simp only [interior,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · rcases h₁ with h₁|h₁
    · exact Or.inl h₁
    have ht := H.pos 0 (by omega)
    exact Or.inr (below_sound hp ((F 0 _ (by omega) (by omega)).add (F 1 0 (by omega)
      (H.pos 1 (by omega)))) h₁)
  have ht := H.pos (m.length-1) (by omega)
  exact hp.inside ((F _ _ (by omega) (H.pos _ (by omega))).add (F _ _ (by omega)
    (by omega))) h₂

theorem missing_sound (hh : MixedHit m w i j b z) (hj : j < m.length)
    (hp : p.At z) (h : missing m f k p = true) : False := by
  simp only [missing,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at h
  obtain ⟨⟨⟨hk,hl⟩,hu⟩,hn⟩ := h
  obtain ⟨c,d,hc,hd,he⟩ := local_label H hh hj hk
    (below_sound hp (F _ _ (by omega) (H.pos _ (by omega))) hl)
    (hp.inside (F _ _ hk (H.pos _ hk)) hu)
  exact hn _ hc _ hd (hp.cross_zero ((F _ _ (by omega) hc).add (F _ _ hk hd)) he)

theorem kill_sound {e : Fail} (h : kill m f full e = true) : False := by
  have hs := H.two
  cases e with
  | sum i a k =>
    simp only [kill,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hi,ha⟩,h⟩ := h
    have hj := H.pos (m.length-1) (by omega)
    have hb : n m (m.length-1)-1 < n m (m.length-1) := by omega
    exact missing_sound H F (H.sums _ _ _ _ hi (by omega) ha hb) (by omega)
      ((F _ _ (by omega) ha).add (F _ _ (by omega) hb)) h
  | diff i a j b k =>
    simp only [kill,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hj,ha,hb⟩,he⟩,hh⟩ := h
    have hp := (F i a (by omega) ha).sub (F j b hj hb)
    exact missing_sound H F (H.diffs _ _ _ _ hi hj ha hb (interior_sound H F hp he))
      (by omega) hp hh
  | diagonal i a b =>
    simp only [kill,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨hi,ha,hb⟩,hh⟩ := h
    exact hh (((F _ _ (by omega) ha).add (F _ _ hi hb)).cross_zero
      ((F _ _ (by omega) (by omega)).add (F _ _ hi (by omega))) (H.diagonal _ _ _ hi ha hb))
  | four i =>
    simp only [kill,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨hi,hf,h₁,h₂,h₃,h₄⟩,ha⟩,hb⟩ := h
    exact H.no_four _ hi hf h₁ h₂ h₃ h₄
      ⟨area_zero (F _ _ (by omega) (by omega)) (F _ _ (by omega) (by omega))
        (F _ _ (by omega) (by omega)) ha,
       area_zero (F _ _ (by omega) (by omega)) (F _ _ (by omega) (by omega))
        (F _ _ (by omega) (by omega)) hb⟩

end MixCert

end Directions.Critical
