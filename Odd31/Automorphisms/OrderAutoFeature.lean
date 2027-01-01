/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoAffine
public import Odd31.Order.OrderScore

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! If d(x,y) denotes the imbalance of the two open half planes, the
sum of its squares around x is fixed by an order symmetry and the sum
of its cubes is multiplied by the common sign. -/

abbrev Label := ℤ × ℤ

def gap (P : Finset ℂ) (x y : ℂ) := ∑ z : P, orient x y z

def weight (P : Finset ℂ) (x : ℂ) (e : ℕ) : ℤ := ∑ y : P, (gap P x y)^e

def mark (P : Finset ℂ) (x : ℂ) : Label := (weight P x 2,weight P x 3)

def adjust (k : ℤ) (d : Label) : Label := (d.1,k*d.2)

variable {P : Finset ℂ} {k : ℤ} {x y : ℂ} {f : ℂ → ℂ}

theorem Signed.gap (h : Signed P P f k) (hx : x ∈ P) (hy : y ∈ P) :
    gap P (f x) (f y) = k * gap P x y := by
  rw [Symmetry.gap,Symmetry.gap,Finset.mul_sum]
  exact Fintype.sum_equiv h.permutation.symm _ _ (by
    intro z
    obtain ⟨z,rfl⟩ := h.permutation.surjective z
    rw [Equiv.symm_apply_apply]
    exact h.reverse hx hy z.property)

theorem Signed.weight (h : Signed P P f k) (hx : x ∈ P) (e : ℕ) :
    weight P (f x) e = k^e * weight P x e := by
  rw [Symmetry.weight,Symmetry.weight,Finset.mul_sum]
  symm
  apply Fintype.sum_equiv h.permutation
  intro y
  change _ = (Symmetry.gap P (f x) (f y))^e
  rw [h.gap hx y.property,mul_pow]

theorem Signed.mark (h : Signed P P f k) (hx : x ∈ P) :
    mark P (f x) = adjust k (mark P x) := by
  rw [Symmetry.mark,Symmetry.mark,h.weight hx,h.weight hx,adjust,pow_succ k 2,
    sq,h.unit,one_mul,one_mul]

variable {α : Type*} {L : List α} {g : α → ℂ}

def values (L : List α) (s : α → α → α → ℕ) (x : α) :=
  L.map fun y => ((L.map (s x y)).sum:ℤ)-L.length

def labels (L : List α) (s : α → α → α → ℕ) : List Label :=
  L.map fun x =>
    let v := values L s x
    ((v.map (· ^ 2)).sum,(v.map (· ^ 3)).sum)

theorem labels_sound (h : Enumerates L g P) (s : α → α → α → ℕ)
    (he : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      (s x y z:ℤ)-1 = orient (g x) (g y) (g z)) :
    labels L s = (L.map g).map (mark P) := by
  rw [labels,List.map_map]
  apply List.map_congr_left
  intro x hx
  have hw (e : ℕ) : ((values L s x).map (· ^ e)).sum = weight P (g x) e := by
    rw [weight,h.sum (fun y => (gap P (g x) y)^e),values,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    simp only [Function.comp_apply]
    rw [gap,h.sum (orient (g x) (g y)), signed_sum L (s x y)
      (fun z => orient (g x) (g y) (g z)) (he _ hx _ hy)]
  exact Prod.ext (hw 2) (hw 3)

def compute (L : List V) (d : ℕ) (M : List Pair) :=
  if M.isEmpty then labels L (signed d) else labels M side

variable {L : List V} {d : ℕ} {M : List Pair}

theorem compute_sound (h : Enumerates L (V.eval d) P)
    (hg : L.all V.good=true) (hm : (M.isEmpty || scaled L M) = true) :
    compute L d M = (L.map (V.eval d)).map (mark P) := by
  unfold compute
  split
  · refine labels_sound h _ ?_
    intro x hx y hy z hz
    rw [List.all_eq_true] at hg
    rw [OrderTypes.signed,V.sturn_eq d (hg _ hx) (hg _ hy) (hg _ hz),orient]
    unfold signReal
    split_ifs <;> decide
  next hn =>
    have he := scaled_sound d ((Bool.or_eq_true_iff.mp hm).resolve_left hn)
    have ht : Enumerates M readPair P := by
      refine ⟨by rw [←he,h.image],?_⟩
      have hl := congrArg List.length he
      simp only [List.length_map] at hl
      exact hl.symm.trans h.card
    rw [he]
    exact labels_sound ht side (fun x _ y _ z _ => side_sound x y z)

end Symmetry

end Directions.Critical
