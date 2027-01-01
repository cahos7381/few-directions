/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderCut
public import Odd31.Order.OrderPalette

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

namespace Check

variable {d : ℕ} {L : List V} {P : Finset ℂ} {p t : V}

def base : V := ⟨0,0,0,0,1⟩

theorem base_eval (d : ℕ) : base.eval d = 0 := by
  apply Complex.ext <;> simp [base,V.eval]

theorem mem (h : Enumerates L (V.eval d) P) (hp : p ∈ L) : p.eval d ∈ P := by
  rw [←h.image]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)

theorem onto (h : Enumerates L (V.eval d) P) {x : ℂ} (hx : x ∈ P) :
    ∃ p ∈ L, p.eval d = x := by
  rw [←h.image] at hx
  exact List.mem_map.mp (List.mem_toFinset.mp hx)

theorem central (h : Enumerates L (V.eval d) P) (hz : base ∈ L) (hp : p ∈ L) :
    p = base ↔ p.eval d = 0 :=
  ⟨by rintro rfl;exact base_eval d,fun e =>
    Palette.injective h hp hz (e.trans (base_eval d).symm)⟩

def noLine (d : ℕ) (L : List V) (q : V → Bool) : Bool :=
  match L.filter q with
  | a::b::_ => decide (a ≠ b) && L.any fun z => !decide (a.sturn d b z = 0 ↔ q z = true)
  | _ => false

theorem noLine_sound (h : Enumerates L (V.eval d) P) (hg : L.all V.good = true)
    {q : V → Bool} {D : ℂ → Prop} (he : ∀ z ∈ L, q z = true ↔ D (z.eval d))
    (hn : noLine d L q = true) : ¬ FullLine P D := by
  unfold noLine at hn
  split at hn
  · next a b R hf =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true',
        decide_eq_false_iff_not] at hn
      obtain ⟨hne,z,hz,hz'⟩ := hn
      have ha : a ∈ L.filter q := by rw [hf];exact List.mem_cons_self
      have hb : b ∈ L.filter q := by
        rw [hf]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨ha,ha'⟩ := List.mem_filter.mp ha
      obtain ⟨hb,hb'⟩ := List.mem_filter.mp hb
      intro hh
      apply hz'
      have hd := List.all_eq_true.mp hg
      rw [V.sturn_eq d (hd a ha) (hd b hb) (hd z hz),signReal_zero,he z hz]
      exact hh _ (mem h ha) _ (mem h hb) ((he a ha).mp ha') ((he b hb).mp hb')
        (fun e => hne (Palette.injective h ha hb e)) _ (mem h hz)
  contradiction

def triple (d : ℕ) (L : List V) : Bool :=
  L.any fun x => L.any fun y => decide (x.sdet d y ≠ 0) &&
    L.any fun z => decide (x.sdet d z ≠ 0) && decide (y.sdet d z ≠ 0)

def sliced (d : ℕ) (L : List V) : Bool :=
  L.all fun t => decide (t=base) || noLine d L (fun x => t.sdet d x == 1) ||
    noLine d L (fun x => t.sdet d x == -1)

def hollow (d : ℕ) (L : List V) : Bool :=
  L.any fun x => decide (x ≠ base) && L.all fun y => x.sdet d y == 0 ||
    noLine d L (fun z => decide (z ≠ base ∧ x.sturn d y z ≠ 0))

def valid (d : ℕ) (L : List V) : Bool :=
  decide (base ∈ L) && L.all V.good && triple d L && sliced d L && hollow d L

theorem valid_sound (h : Enumerates L (V.eval d) P) (hv : valid d L = true) : Guard P := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hb,hg⟩,ht⟩,hs⟩,hh⟩ := hv
  have hu := List.all_eq_true.mp hg
  constructor
  · simp only [triple,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,ne_eq,
      V.sdet_eq,signReal_zero] at ht
    obtain ⟨x,hx,y,hy,e,z,hz,f,g⟩ := ht
    exact ⟨_,mem h hx,_,mem h hy,_,mem h hz,e,f,g⟩
  · intro t ht hn he
    obtain ⟨z,hz,rfl⟩ := onto h ht
    simp only [sliced,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
    have hp (k : ℤ) (x : V) (_ : x ∈ L) :
        (z.sdet d x == k) = true ↔ sideOf (z.eval d) k (x.eval d) := by
      rw [beq_iff_eq,V.sdet_eq,sideOf]
    rcases hs z hz with (e|e)|e
    · exact hn ((central h hb hz).mp e)
    · exact noLine_sound h hg (hp 1) e he.1
    exact noLine_sound h hg (hp (-1)) e he.2
  simp only [hollow,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,V.sdet_eq,signReal_zero] at hh
  obtain ⟨x,hx,hn,hx'⟩ := hh
  refine ⟨_,mem h hx,(central h hb hx).not.mp hn,?_⟩
  intro y hy he
  obtain ⟨w,hw,rfl⟩ := onto h hy
  apply noLine_sound h hg _ ((hx' w hw).resolve_left he)
  intro z hz
  simp only [decide_eq_true_eq,remnant,ne_eq,central h hb hz,
    V.sturn_eq d (hu _ hx) (hu _ hw) (hu _ hz),signReal_zero]

end Check

end OrderTypes

end Directions.Critical
