module

public import Addenda.Configurations.AxisMoment
public import Addenda.Configurations.AxisCube

/-!
# The four-set relation and all its two-term partial sums
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

def productOf (X : Finset ℂ) := ∏ x ∈ X, x

def moment (X : Finset ℂ) (p r : ℂ) := p*(∑ x ∈ X, x) + r*(∑ x ∈ X, x⁻¹)

def remainder (A : Finset ℂ) (u : ℂ) :=
  (quadruples A u (-u)).filter fun X => ¬splitQuad X (code u)

theorem mem_rem : X ∈ remainder A u ↔ X ⊆ A ∧ X.card = 4 ∧
    OnConic (insert (-u) (insert u X)) ∧ ¬splitQuad X (code u) := by
  simp only [remainder,mem_filter,quadruples,mem_powersetCard,and_assoc]

theorem products (hh : 0 < h) (hr : X ⊆ roots h) : productOf X ∈ roots h := by
  rw [mem_roots hh,productOf,←prod_pow]
  exact prod_eq_one (fun x hx => (mem_roots hh).mp (hr hx))

theorem units_four (hu : Phase.UnitSet X) (hx : X.card = 4) (hX : X = {a,b,c,d}) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a',b',c',d',hab,hac,had,hbc,hbd,hcd,hh⟩ := card_eq_four.mp hx
  have hv (x) (h : x ∈ X) := unit_ne (hu x h)
  rw [hX] at hv hh
  have he : ∀ x : ℂ, x ∈ ({a,b,c,d} : Finset ℂ) ↔ x ∈ ({a',b',c',d'} : Finset ℂ) :=
    fun x => by rw [hh]
  simp only [mem_insert,mem_singleton] at hv he
  grind

theorem moment_four (hu : Phase.UnitSet X) (hx : X.card = 4) (hX : X = {a,b,c,d}) (p : ℂ) :
    moment X p (productOf X) = vertexSum a b c d p := by
  obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := units_four hu hx hX
  simp [moment,productOf,vertexSum,hX,hab,hac,had,hbc,hbd,hcd]
  field_simp
  ring

theorem moment_pair (hu : Phase.UnitSet X) (hx : X.card = 4) (hX : X = {a,b,c,d}) (p : ℂ) :
    moment {a,b} p (productOf X) = (a+b)*(p+c*d) := by
  obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := units_four hu hx hX
  simp [moment,productOf,hX,hab,hac,had,hbc,hbd,hcd]
  field_simp
  ring

theorem Pair.whole (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (he : X ∈ remainder A u) :
    moment X (code u) (productOf X) = 0 := by
  obtain ⟨hs,hx,ht,_⟩ := mem_rem.mp he
  obtain ⟨a,b,c,d,hab,_,_,_,_,hcd,hX⟩ := card_eq_four.mp hx
  rw [moment_four (fun _ h => q.unit _ (hs h)) hx hX]
  exact (q.vertex_sum ha hs hx hX hab hcd).mp ht


theorem Pair.part (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (he : X ∈ remainder A u)
    (hb : B ⊆ X) (hc : B.card = 2) : moment B (code u) (productOf X) ≠ 0 := by
  have h₁ := q.whole ha he
  obtain ⟨hs,hx,_,hn⟩ := mem_rem.mp he
  have hd : (X \ B).card = 2 := by rw [card_sdiff_of_subset hb,hx,hc]
  obtain ⟨a,b,_,hB⟩ := card_eq_two.mp hc
  obtain ⟨c,d,_,hC⟩ := card_eq_two.mp hd
  have hX : X = {a,b,c,d} := by
    have h₀ := union_sdiff_of_subset hb
    rw [hC,hB] at h₀
    ext x
    have h' := congrArg (fun T : Finset ℂ => x ∈ T) h₀
    simp only [mem_union,mem_insert,mem_singleton] at h' ⊢
    tauto
  have hu : Phase.UnitSet X := fun _ h => q.unit _ (hs h)
  rw [moment_four hu hx hX] at h₁
  rw [hB,moment_pair hu hx hX]
  exact fun he => hn (split_of_pair hX (q.axis_ne (hs (by rw [hX];simp)))
    (q.axis_ne (hs (by rw [hX];simp))) h₁ he)

theorem Pair.sum_ne (q : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (he : X ∈ remainder A u) : (∑ x ∈ X, x) ≠ 0 := by
  intro hh
  have h₁ := q.whole ha he
  obtain ⟨hs,hx,_,hn⟩ := mem_rem.mp he
  have hu : Phase.UnitSet X := fun _ h => q.unit _ (hs h)
  apply hn
  left
  rw [←axis_zero hu hx]
  obtain ⟨r,hr,hr'⟩ := order_axis hx
  obtain ⟨hs',ht',hX⟩ := parts hx hr
  have hv (y : ℂ) (hy : y ≠ 0) : det (axis X) y = 0 := by
    rw [hr',←vertex_iff (hu _ (mem_offDiag.mp hs').1) (hu _ (mem_offDiag.mp hs').2.1)
      (hu _ (mem_offDiag.mp ht').1) (hu _ (mem_offDiag.mp ht').2.1)
      (mem_offDiag.mp hs').2.2 (mem_offDiag.mp ht').2.2 hy,←moment_four hu hx hX]
    simpa only [moment,hh,mul_zero,zero_add] using h₁
  have h₂ := hv 1 one_ne_zero
  have h₃ := hv Complex.I Complex.I_ne_zero
  simp [det] at h₂ h₃
  exact Complex.ext h₃ h₂

end Trace

end Directions
