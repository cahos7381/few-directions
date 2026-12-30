module

public import Addenda.Incidence.QuartUpper

/-!
# A cubic list for the punctured polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

open Chord

def sites (h : ℕ) (p : ℂ) := (roots h).filter fun x => partner p x ∈ roots h

def boundedSites (h : ℕ) (p : ℂ) :=
  if (sites h p).card ≤ 18 then sites h p else ∅

def layouts (h : ℕ) (p t : ℂ) :=
  ((insert t (boundedSites h p)).powerset).image fun E => affineClass (figure (roots h \ both E) p)

def poles (x y z : ℂ) := Polar.meet (x*x,x+x) (y*z,y+z)

def batch (h : ℕ) (f : ℂ → ℂ → ℂ → Finset (Set (Finset ℂ))) :=
  (roots h ×ˢ roots h ×ˢ roots h).biUnion (fun p => f p.1 p.2.1 p.2.2)

def punctured (h : ℕ) := batch h (fun q x y => layouts h (Spectrum.meet q x y) 0) ∪
  batch h (fun q x t => layouts h (Spectrum.meet q x x) t) ∪
  batch h (fun x y z => layouts h (poles x y z) 0)

def menu (n : ℕ) := (Icc (n-2) (n+18)).biUnion punctured

theorem layouts_size (h : ℕ) (p t : ℂ) : (layouts h p t).card ≤ 2^19 := by
  have hm : (boundedSites h p).card ≤ 18 := by unfold boundedSites;split <;> simp_all
  refine card_image_le.trans ?_
  rw [card_powerset]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (card_insert_le ..).trans (by omega)

theorem batch_size (hh : 0 < h) {f : ℂ → ℂ → ℂ → Finset (Set (Finset ℂ))}
    (ht : ∀ x y z, (f x y z).card ≤ 2^19) : (batch h f).card ≤ h^3*2^19 := by
  have he : (roots h ×ˢ roots h ×ˢ roots h).card = h^3 := by
    rw [card_product,card_product,card_roots hh];ring
  rw [←he]
  exact card_biUnion_le_card_mul _ _ _ fun _ _ => ht ..

theorem punctured_size (hh : 0 < h) : (punctured h).card ≤ 3*(h^3*2^19) := by
  unfold punctured
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_union_le ..) (batch_size hh (fun _ _ _ => layouts_size ..))).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (batch_size hh (fun _ _ _ => layouts_size ..))
    (batch_size hh (fun _ _ _ => layouts_size ..))) _).trans
  exact le_of_eq (by ring)

theorem menu_size (hn : 3 ≤ n) : (menu n).card ≤ 63*((n+18)^3*2^19) := by
  have ht : (Icc (n-2) (n+18)).card ≤ 21 := by rw [Nat.card_Icc];omega
  have hs : ∀ h ∈ Icc (n-2) (n+18), (punctured h).card ≤ 3*((n+18)^3*2^19) := by
    intro h hh
    rw [mem_Icc] at hh
    exact (punctured_size (by omega : 0<h)).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
  exact (card_biUnion_le_card_mul _ _ _ hs).trans
    ((Nat.mul_le_mul_right _ ht).trans (le_of_eq (by ring)))

end Quartic

end Trace

end Directions
