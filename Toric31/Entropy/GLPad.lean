/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLMass

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

/-- A uniform coordinate bound on the finite exponent set. -/
def Bounded (B : Finset (Grid d)) (H : ℕ) : Prop :=
  ∀ b ∈ B, ∀ i, -(H:ℤ) ≤ b i ∧ b i ≤ H

theorem bounded_exists (B : Finset (Grid d)) : ∃ H : ℕ, 0 < H ∧ Bounded B H := by
  let H := ∑ b∈B, ∑ i, (b i).natAbs
  refine ⟨H+1, by omega, fun b hb i => ?_⟩
  have hb' : ∑ j, (b j).natAbs ≤ H := single_le_sum (f := fun u : Grid d => ∑ j, (u j).natAbs)
    (fun _ _ => Nat.zero_le _) hb
  have hi : (b i).natAbs ≤ ∑ j, (b j).natAbs :=
    single_le_sum (f := fun j => (b j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

def pad (d N H : ℕ) : Finset (Grid d) :=
  Fintype.piFinset fun _ => Finset.Ico (-(H:ℤ)) ((N:ℤ)+H)

theorem pad_card (d N H : ℕ) : (pad d N H).card = (N+2*H)^d := by
  have he : ((N:ℤ)+H+H).toNat = N+2*H := by omega
  simp [pad,Fintype.card_piFinset,Int.card_Ico,he]

theorem pad_move (hb : Bounded B H) {n : Grid d} (hn : n∈box d N)
    {b : Grid d} (h : b∈B) : n+b∈pad d N H := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨hl,hu⟩ := mem_box.mp hn i
  obtain ⟨h₁,h₂⟩ := hb b h i
  rw [mem_Ico, Pi.add_apply]
  omega

/-- Linear weighted isoperimetry at one test scale. -/
def Test (B : Finset (Grid d)) (c y : ℝ) : Prop :=
  ∀ U W S : Finset (Grid d), ∀ f g : Grid d → ℝ,
    (∀ x ∈ U, 0 ≤ f x) → (∀ z ∈ W, 0 ≤ g z) →
    (∀ x ∈ U, ∀ b ∈ B, x+b ∈ W ∧ f x ≤ g (x+b)) →
    y*d*((∑ z ∈ W, g z) - ∑ x ∈ U, f x) ≥
      c*(((d:ℝ)+1)*(∑ x ∈ U∩S, f x) - (S.card/y^d)*∑ x ∈ U, f x)

variable (h : Twisted B q v A C L e)

theorem Twisted.transfer (U : Finset (Grid d)) (m : ℕ) (level : ℝ)
    (S : Finset (Grid d)) (n : Grid d) (i : B) :
    weight (h.inputs U m level) (gTag q v A U m level) S n ≤
    weight (fun _ => h.target) (gTag q v h.target U m level) S (n+i.val) := by
  apply weight_translate (h.move_inj i)
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  exact ⟨h.into i (mem_image_of_mem _ hx),hg i⟩

theorem Twisted.boundary (hb : Bounded B H) (hiso : Test B c y)
    (N m : ℕ) (level : ℝ) :
    let U := box d N
    let D := h.inputs U m level
    let F := gTag q v A U m level
    c*(((d:ℝ)+1)*(∑ n∈U, (((D n).filter fun x => n∈F n x).card:ℝ)) -
      (∑ n∈U, ∑ x∈D n, ((F n x).card:ℝ))/y^d) ≤
    y*d*(((pad d N H).card:ℝ)*h.target.card - ∑ n∈U, ((D n).card:ℝ)) := by
  intro U D F
  rw [←nsmul_eq_mul,←sum_const]
  refine collect (G:=gTag q v h.target U m level) (E:=fun _ => h.target)
    (fun _ _ _ _ => gTagSub ..) (fun _ _ _ _ => gTagSub ..) ?_
  intro S
  apply hiso
  · intro n _
    unfold weight
    positivity
  · intro n _
    unfold weight
    positivity
  intro n hn b hb'
  exact ⟨pad_move hb hn hb',h.transfer U m level S n ⟨b,hb'⟩⟩

end Label.General

end ComplexGap


end Directions.Critical
