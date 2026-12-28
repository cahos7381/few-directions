module

public import Directions.Conic.TypeFixed

/-!
# The reflection of a single run and the four motions of equal arcs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem fixes_of_into (h : ∀ x∈S,F x∈S) : S.image F=S := by
  apply eq_of_subset_of_card_le (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h _ hy)
  rw [card_image_of_injective _ F.injective]

theorem reverse_arc (hg : ‖g‖=1) (hx : x∈arc g n) :
    Symmetry.reflection (g^(n-1)) x∈arc g n := by
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  exact mem_arc.mpr ⟨n-1-i,by omega,(flip hg (by omega)).symm⟩

theorem single_motion (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    (arc g n).image F=arc g n ↔
      F=AffineEquiv.refl _ _ ∨ F=Symmetry.reflection (g^(n-1)) := by
  constructor
  · intro he
    have hv : 5≤(arc g n).card := by rw [hd.card (unit_ne hg) (by omega)];exact hn
    obtain ⟨-,⟨h,h₁⟩|⟨h,h₁⟩⟩ := fixes_power (by omega) hd hg (single_unit hg) hv
      (e:=1) (by simp) he
    · rw [pow_one] at h₁
      exact .inl (by rwa [h₁,Symmetry.rotation_one] at h)
    rw [pow_one] at h₁
    exact .inr (by rwa [h₁] at h)
  rintro (rfl|rfl)
  · exact image_id
  exact fixes_of_into (fun _ => reverse_arc hg)

theorem twin_eq (g : ℂ) (q : ℕ) (x : ℂ) :
    x∈twinSet g (-1) q q ↔ x^2∈arc (g^2) q := by
  rw [paired_iff le_rfl (by omega)]
  simp

theorem twin_motion (hq : 3≤q) (hg : ‖g‖=1) (hd : Distinct (g^2) (2*q-1)) :
    (twinSet g (-1) q q).image F=twinSet g (-1) q q ↔
      ∃ z : ℂ, (F=Symmetry.rotation z ∧ z^2=1) ∨
        (F=Symmetry.reflection z ∧ z^2=(g^2)^(q-1)) := by
  have hh : ‖g^2‖=1 := by rw [norm_pow,hg,one_pow]
  constructor
  · intro he
    have hd' : Distinct (g^2) (q+q-1) := by rwa [←two_mul]
    have hv : 5≤(twinSet g (-1) q q).card := by
      rw [paired_size hg hd' (by omega) (by omega)];omega
    have hd'' : Distinct (g^2) (2*q-2) := fun i hi ht => hd _ hi (by omega)
    exact ⟨F 1,(fixes_power hq hd'' hh (paired_unit hg) hv (square_image le_rfl) he).2⟩
  rintro ⟨z,⟨rfl,hz⟩|⟨rfl,hz⟩⟩
  · apply fixes_of_into
    intro x hx
    have hn : z≠0 := by rintro rfl;norm_num at hz
    rw [twin_eq,Symmetry.rotation_apply hn,mul_pow,hz,one_mul]
    exact (twin_eq ..).mp hx
  apply fixes_of_into
  intro x hx
  have h₁ := pow_ne_zero (q-1) (unit_ne hh)
  have hn : z≠0 := fun h => h₁ (by rw [←hz,h];norm_num)
  rw [twin_eq,Symmetry.reflection_apply hn,mul_pow,hz,←map_pow (starRingEnd ℂ),
    ←Symmetry.reflection_apply h₁]
  exact reverse_arc hh ((twin_eq ..).mp hx)

end Turn.Shapes

end Directions
