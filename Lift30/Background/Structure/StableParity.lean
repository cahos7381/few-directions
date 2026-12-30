module

public import Lift30.Background.Structure.StableSources

/-!
# The regular polygon has even order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {P A I : Finset ℂ} {D h : ℕ}

theorem Layered.chords (b : Layered P A D h) : codes A ⊆ roots (2*h) := by
  rw [b.layer.dirs,←neg_roots]
  exact image_subset_iff.mpr (fun _ hx => Moving.neg_root (by have := b.pos;omega)
    (even_two_mul _) (twice_root b.pos hx))

theorem Layered.base (b : Layered P A D h) : codes (insert 0 A) ⊆ roots (2*h) := by
  rw [codes_centre b.main.onCurve]
  exact union_subset b.chords (fun _ hx => twice_root b.pos (squares_subset_roots b.pos b.layer.sub hx))

theorem Poles.gap {U : Finset ℂ} (b : Layered P A D h) (i : Poles P A I D)
    (hu : U ⊆ roots (2*h)) (hs : U ⊆ codes P) :
    U.card + (twins P I).card * imbalance A + 10*(D-1) ≤
      A.card + D*(P \ A).card + 28*(D-1)^2 := by
  have he : (D-1)+1 = D := by have := b.two;omega
  have hc := card_sdiff_add_card_eq_card b.main.sub
  linarith only [i.lower b hu hs,b.limit,congrArg (D * ·) hc,congrArg (· * A.card) he]

theorem Poles.small {U : Finset ℂ} (b : Layered P A D h) (i : Poles P A I D)
    (hu : U ⊆ roots (2*h)) (hs : U ⊆ codes P) :
    U.card + (twins P I).card * imbalance A < 2*A.card := by
  have ht : (P \ A).card ≤ 2*D := by
    have := b.main.bound
    have := card_sdiff_add_card_eq_card b.main.sub
    have := b.two
    omega
  have hD : (D-1)^2 ≤ D^2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
  have h₂ : D^2 ≤ D^7 := Nat.pow_le_pow_right (by have := b.two;omega) (by decide)
  have h₃ : 1 ≤ D^7 := Nat.one_le_pow 7 D (by have := b.two;omega)
  linarith only [i.gap b hu hs,Nat.mul_le_mul_left D ht,hD,h₂,h₃,b.big,Nat.zero_le (D-1)]

theorem Layered.even (b : Layered P A D h) : Even h := by
  obtain ⟨I,i⟩ := b.poles
  by_contra ho
  have ho' := Nat.not_even_iff_odd.mp ho
  have hf : AntipodeFree A := by
    intro x hx hn
    have he := (mem_roots b.pos).mp (b.layer.sub hn)
    rw [ho'.neg_pow,(mem_roots b.pos).mp (b.layer.sub hx)] at he
    norm_num at he
  by_cases hz : 0 ∈ P
  · have ht := i.small b b.base (codes_mono (insert_subset hz b.main.sub))
    have hl := b.layer.large b.pos hf b.main.onCurve
    omega
  have ht := i.small b b.chords (codes_mono b.main.sub)
  have h₁ := i.sizes b
  rw [ite_eq_right hz] at h₁
  have hu := card_sdiff_add_card_eq_card b.main.sub
  have hi : 1 ≤ (twins P I).card := by
    have := b.two
    have := b.near
    have := i.count
    omega
  have hd : Disjoint A (negs A) := disjoint_left.mpr fun x hx hy => hf x hx (mem_negs.mp hy)
  have hb : imbalance A = A.card := by
    rw [imbalance,both,card_union_of_disjoint hd,negs_size];omega
  rw [hb,b.layer.card b.pos] at ht
  have := b.layer.size b.pos
  have := Nat.mul_le_mul_right A.card hi
  omega

theorem Layered.no_centre (b : Layered P A D h) (hg : General P) : 0 ∉ P := by
  intro h
  exact Nat.not_even_iff_odd.mpr (b.layer.odd b.pos
    ((hg.mono (insert_subset h b.main.sub)).antipodeFree b.main.onCurve)) b.even

end LinearBound

end Directions
