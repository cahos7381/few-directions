/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderParallel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! A certified table of small integers avoids a field calculation on
every quadruple. Rows and columns carry the point labels. Zero is a loop
and a positive entry is the first parallel representative. -/

namespace Palette

variable {α : Type} {P : Finset ℂ} {L : List α} {f : α → ℂ} {a b c d : α}

theorem injective (h : Enumerates L f P) (ha : a ∈ L) (hb : b ∈ L) (he : f a = f b) :
    a = b := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  exact congrArg L.get (h.equiv.injective (Subtype.ext he))

abbrev Test (α : Type) := α → α → α × α → Bool

variable [DecidableEq α] {W : List (α × α)} {t : Test α}

def good (L : List α) (W : List (α × α)) : Bool :=
  W.all fun w => decide (w.1 ∈ L ∧ w.2 ∈ L ∧ w.1 ≠ w.2)

def color (W : List (α × α)) (t : Test α) (a b : α) : ℕ :=
  if a=b then 0 else W.findIdx (t a b) + 1

def table (L : List α) (W : List (α × α)) (t : Test α) : List (List ℕ) :=
  L.map fun a => L.map fun b => color W t a b

def bounded (n : ℕ) (T : List (List ℕ)) : Bool :=
  T.all fun r => r.all fun i => decide (i ≤ n)

def delta (i j : ℕ) : ℤ := if i=0 ∨ j=0 ∨ i=j then 1 else 0

def sum (T : List (List ℕ)) (g : ℕ → ℤ) : ℤ :=
  (T.map fun r => (r.map g).sum).sum

def mass (T : List (List ℕ)) : ℤ := sum T (fun i => sum T (delta i))

omit [DecidableEq α] in
theorem find_congr {p q : α × α → Bool}
    (h : ∀ w ∈ W, (p w = true ↔ q w = true)) : W.findIdx p = W.findIdx q := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    simp only [List.findIdx_cons,h w List.mem_cons_self,
      ih (fun z hz => h z (List.mem_cons_of_mem w hz))]

def Tests (L : List α) (f : α → ℂ) (W : List (α × α)) (t : Test α) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ w ∈ W, t a b w = true ↔ det (f b-f a) (f w.2-f w.1) = 0

omit [DecidableEq α] in
theorem nonzero (h : Enumerates L f P) (ha : a ∈ L) (hb : b ∈ L) (hn : a ≠ b) :
    f b - f a ≠ 0 :=
  sub_ne_zero.mpr fun he => hn (injective h ha hb he.symm)

theorem find_iff (h : Enumerates L f P) (hw : good L W = true) (ht : Tests L f W t)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) (hn : a ≠ b) (hm : c ≠ d)
    (hl : W.findIdx (t a b) < W.length) :
    W.findIdx (t a b) = W.findIdx (t c d) ↔ det (f b-f a) (f d-f c) = 0 := by
  constructor
  · intro he
    let w := W[W.findIdx (t a b)]
    have hw' : w ∈ W := List.getElem_mem hl
    have hx : t a b w = true := List.findIdx_getElem (w:=hl)
    have hy : t c d w = true := by
      have hl' : W.findIdx (t c d) < W.length := he ▸ hl
      have e : w = W[W.findIdx (t c d)] := by unfold w; simp only [he]
      rw [e]
      exact List.findIdx_getElem
    have hx' := (ht a ha b hb w hw').mp hx
    have hy' := (ht c hc d hd w hw').mp hy
    simp only [good,List.all_eq_true,decide_eq_true_eq] at hw
    obtain ⟨h₁,h₂,h₃⟩ := hw w hw'
    apply IndexedSpokes.det_line_zero (nonzero h h₁ h₂ h₃)
    · rw [det_swap,hx',neg_zero]
    rw [det_swap,hy',neg_zero]
  intro he
  apply find_congr
  intro w hw'
  rw [ht _ ha _ hb _ hw',ht _ hc _ hd _ hw']
  constructor
  · exact IndexedSpokes.det_line_zero (nonzero h ha hb hn) he
  rw [det_swap] at he
  exact IndexedSpokes.det_line_zero (nonzero h hc hd hm) (neg_eq_zero.mp he)


theorem color_ok (h : Enumerates L f P) (hw : good L W = true) (ht : Tests L f W t)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hl : color W t a b ≤ W.length) :
    delta (color W t a b) (color W t c d) = par (f a) (f b) (f c) (f d) := by
  by_cases hn : a=b
  · subst b
    simp [delta,color,par,det]
  by_cases hm : c=d
  · subst d
    simp [delta,color,par,det]
  simp only [color,ite_eq_right hn] at hl
  have he := find_iff h hw ht ha hb hc hd hn hm hl
  simp only [delta,par,color,ite_eq_right hn,ite_eq_right hm,Nat.succ_ne_zero,false_or,
    Nat.add_right_cancel_iff,he]

theorem mass_eq (h : Enumerates L f P) (hw : good L W = true) (ht : Tests L f W t)
    {T : List (List ℕ)} (he : table L W t = T) (hb : bounded W.length T = true) :
    mass T = energy P := by
  subst T
  have hl (a : α) (ha : a ∈ L) (b : α) (hb' : b ∈ L) : color W t a b ≤ W.length := by
    simp only [bounded,List.all_eq_true,decide_eq_true_eq] at hb
    exact hb _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb')
  have hq := four_eq h (fun a b c d => delta (color W t a b) (color W t c d))
    (fun a ha b hb c hc d hd => color_ok h hw ht ha hb hc hd (hl a ha b hb))
  simpa only [mass,sum,table,four,List.map_map,Function.comp_def] using hq

def pick [Inhabited α] (L : List α) (J : List (ℕ × ℕ)) : List (α × α) :=
  J.map fun p => (L.getD p.1 default,L.getD p.2 default)

def quad (d : ℕ) (a b : V) (w : V × V) : Bool := (b.sub a).sdet d (w.2.sub w.1) == 0

theorem quad_tests {d : ℕ} {S : List V} {U : List (V × V)}
    (hg : S.all V.good = true) (hw : good S U = true) : Tests S (V.eval d) U (quad d) := by
  simp only [good,List.all_eq_true,decide_eq_true_eq] at hw
  rw [List.all_eq_true] at hg
  intro a ha b hb w h
  rw [quad,beq_iff_eq,V.sdet_eq,V.sub_eval d (hg _ hb) (hg _ ha),
    V.sub_eval d (hg _ (hw _ h).2.1) (hg _ (hw _ h).1),signReal_zero]

theorem quad_eq {d : ℕ} {S : List V} {T : List (List ℕ)} (J : List (ℕ × ℕ))
    (h : Enumerates S (V.eval d) P) (hg : S.all V.good = true) (hw : good S (pick S J) = true)
    (he : table S (pick S J) (quad d) = T) (hb : bounded J.length T = true) :
    mass T = energy P := by
  apply mass_eq h hw (quad_tests hg hw) he
  simpa only [pick,List.length_map] using hb

end Palette

end OrderTypes

end Directions.Critical
