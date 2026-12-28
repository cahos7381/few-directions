module

public import Directions.NearMinimum.WireSwap

/-!
# Consecutive exchanges have the same sign
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w h g b₀ s e N M K : ℕ}

def busy (P : Finset ℂ) (s : ℕ) (p : ℂ) : Prop := ∀ i<9, active P (s+i) p

theorem busy.mem (hh : busy P s p) : p∈P := (hh 0 (by decide)).next.fst


namespace Regular
variable (hP : Regular P)
include hP

theorem keeps (h₁ : active P i p) (h₂ : active P (i+1) p) : step P (i+1) p=step P i p := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  have hne : x≠y := by
    rintro rfl
    have := hx.index hy
    omega
  have hn : place P (i+1) x ≠ place P (i+1) y :=
    fun he => hne (hP.place_inj _ hx.snd hy.snd he)
  have h := hP.swap hx
  have h' := hP.swap hy
  have h'' := (hP.swap hx.flip).2.2.2
  unfold step at *
  omega

theorem sign (h : busy P s p) (hi : i<9) : step P (s+i) p=step P s p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (hP.keeps (h i (by omega)) (h (i+1) hi)).trans (ih (by omega))

theorem track (h : busy P s p) (hi : i≤9) :
    place P (s+i) p=place P s p+i*step P s p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h₀ := hP.sign h (i:=i) (by omega)
    rw [←Nat.add_assoc s i 1, Nat.cast_succ]
    change place P (s+i+1) p - place P (s+i) p=step P s p at h₀
    linear_combination h₀+ih (by omega)

theorem track_pair (hp : busy P s p) (hq : busy P s q) (hi : i<9) (he : Edge P (s+i) p q) :
    step P s q= -step P s p ∧ place P s q=place P s p+(2*(i:ℤ)+1)*step P s p := by
  obtain ⟨-,h₁,h₂,-⟩ := hP.swap he
  rw [hP.sign hp hi,hP.sign hq hi] at h₁
  refine ⟨h₁,?_⟩
  rw [hP.track hp hi.le,hP.track hq hi.le,hP.sign hp hi,h₁] at h₂
  linear_combination h₂

end Regular

end Wiring

end Directions
