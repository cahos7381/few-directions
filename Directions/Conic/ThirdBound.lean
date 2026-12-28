module

public import Directions.Occupancy.ViewEnergy

/-!
# An explicit energy inequality with an arbitrary set of observers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Third

variable {v m d w L o b : ℕ}

theorem choose_width (hv : 200 ≤ v) (hm : v ≤ 2*m) (hd : d ≤ m) :
    ∃ L : ℕ, 0 < L ∧ 2*L*v ≤ 21*m ∧ 8*(d/L) ≤ v-10 := by
  let L := 8*m/(v-10)+1
  have hl : 0 < L := Nat.succ_pos _
  have he := (Nat.div_lt_iff_lt_mul (show 0 < v-10 by omega)).mp
    (Nat.lt_succ_self (8*m/(v-10)))
  change 8*m < L*(v-10) at he
  refine ⟨L,hl,?_,?_⟩
  · have h₁ := Nat.mul_le_mul_left (8*m/(v-10)) (show 19*v ≤ 20*(v-10) by omega)
    unfold L
    linarith only [h₁,Nat.div_mul_le_self (8*m) (v-10),hm,Nat.zero_le m]
  apply Nat.le_of_mul_le_mul_right _ hl
  linarith only [Nat.div_mul_le_self d L,hd,he.le]

theorem aggregate (hv : 200 ≤ v) (hd : d ≤ m)
    (hu : 2*L*v ≤ 21*m) (hl : 8*(d/L) ≤ v-10)
    (h₁ : (v-3)*o ≤ w+o*(7+d/L*4))
    (h₂ : w^2 ≤ d*(L*L)*((v-3)*(2*o+(v-3)*b))) :
    v^3*o^2 ≤ 500*m^3*(2*o+v*b) := by
  have hw : 19*v*o ≤ 40*w := by
    have h₃ := Nat.mul_le_mul_right o (show 160*(d/L)+200 ≤ 20*v by omega)
    have h₄ := Nat.mul_le_mul_right o (show v ≤ v-3+3 by omega)
    have h₅ := Nat.mul_le_mul_right o hv
    linarith only [h₁,h₃,h₄,h₅]
  have h₃ := Nat.pow_le_pow_left hw 2
  have h₄ : w^2 ≤ m*(L*L)*(v*(2*o+v*b)) := h₂.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul (Nat.sub_le ..)
      (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le ..)))))
  have h₅ := Nat.mul_le_mul_right (m*v*(2*o+v*b)) (Nat.pow_le_pow_left hu 2)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 361*v by omega)
  linarith only [Nat.mul_le_mul_left (v^2) h₃, Nat.mul_le_mul_left (v^2) h₄,h₅,
    Nat.zero_le (m^3*v*(2*o+v*b))]

open Views Corners

variable {P V S O : Finset ℂ}

theorem scene {R : Finset ℝ} (a : Board S P R) (ho : O ⊆ P) (hv : 200 ≤ v) (hv' : S.card+1 = v)
    (hm : v ≤ 2*m) (hd : R.card ≤ m)
    (hc : ∀ A ⊆ O, OnConic A → A.card ≤ b) :
    v^3*O.card^2 ≤ 500*m^3*(2*O.card+v*b) := by
  obtain ⟨L,hL,hu,hl⟩ := choose_width hv hm hd
  let I := range (S.card-2)
  let B := fun (_ : ℕ) => O
  have hi : ∀ i ∈ I, i+2 < S.card := fun _ h => by have := mem_range.mp h;omega
  have ht : I.card = v-3 := by unfold I;rw [card_range];omega
  have hs : ∀ i ∈ I, B i ⊆ O := fun _ _ => Subset.refl _
  have hq : a.Sparse I B b := by
    intro i _ q hq _
    exact hc _ (locus_subset _ q) (conic_locus hq)
  have h₁ := a.lower ho hs hi hL
  have h₂ := a.upper ho hs hi hq hL
  simp only [B,sum_const,smul_eq_mul,ht] at h₁ h₂
  exact aggregate hv hd hu hl h₁ h₂

theorem maximum (O : Finset ℂ) :
    ∃ A ⊆ O, OnConic A ∧ ∀ B ⊆ O, OnConic B → B.card ≤ A.card := by
  classical
  let X := O.powerset.filter OnConic
  have he : OnConic ∅ := ⟨1,0,0,0,0,0,Or.inl one_ne_zero,by simp⟩
  have hx : X.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩
  obtain ⟨A,hA,hmax⟩ := X.exists_max_image card hx
  obtain ⟨ha,he⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp ha,he,fun B hb hq =>
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hb,hq⟩)⟩

end Third

end Directions
