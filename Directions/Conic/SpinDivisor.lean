module

public import Directions.Conic.SpinTwins

/-!
# The admissible polygon orders are the multiples of the smallest one
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem FitsOrder.ellipse (h : FitsOrder P n) (hn : 0<n) : OnEllipse P := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,fun _ hx => roots_unit hn (hF (mem_image_of_mem _ hx))⟩

theorem FitsOrder.normal (he : FitsOrder P n) (hn : 0<n) (hp : 5≤P.card)
    (hu : UnitSet (P.image L)) (h₁ : 1∈P.image L) : P.image L⊆roots n := by
  obtain ⟨G,hG⟩ := he
  intro x hx
  rw [mem_roots hn]
  apply normalized_power hn (by rw [card_image_of_injective _ L.injective];exact hp) hu h₁ hx
    (L:=L.symm.trans G)
  simpa [image_image,Function.comp_def] using hG

theorem FitsOrder.gcd (h₁ : FitsOrder P m) (h₂ : FitsOrder P n) (hm : 0<m) (hn : 0<n)
    (hp : 5≤P.card) : FitsOrder P (m.gcd n) := by
  obtain ⟨F,A,he,hu,ha⟩ := as_circle (h₁.ellipse hm) (by omega)
  have ht : UnitSet (P.image F) := by rw [he];exact hu
  have ho : 1∈P.image F := by rw [he];exact mem_coords.mpr ha
  refine ⟨F,fun x hx => ?_⟩
  have hx₁ := (mem_roots hm).mp (h₁.normal hm hp ht ho hx)
  have hx₂ := (mem_roots hn).mp (h₂.normal hn hp ht ho hx)
  obtain ⟨k,hk⟩ := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx₁) (orderOf_dvd_of_pow_eq_one hx₂)
  rw [mem_roots (Nat.gcd_pos_of_pos_left n hm),hk,pow_mul,pow_orderOf_eq_one,one_pow]

theorem exact_iff (hp : 5≤P.card) :
    ExactOrder P h ↔ 0<h ∧ FitsOrder P h ∧ ∀ j, 0<j → FitsOrder P j → h≤j := by
  refine ⟨fun he => ⟨he.1,he.fits,fun _ => he.min⟩,?_⟩
  rintro ⟨hh,hf,hm⟩
  refine ⟨hh,fun j hj => ⟨fun he => ?_,hf.more hh hj⟩⟩
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left j hh)
    (hm _ (Nat.gcd_pos_of_pos_left j hh) (hf.gcd he hh hj hp)))

theorem FitsOrder.least (hf : FitsOrder P h) (hh : 0<h) (hp : 5≤P.card) :
    ∃ k, ExactOrder P k := by
  have hx : ∃ k, 0<k ∧ FitsOrder P k := ⟨h,hh,hf⟩
  exact ⟨Nat.find hx,(exact_iff hp).mpr ⟨(Nat.find_spec hx).1,(Nat.find_spec hx).2,
    fun _ hk he => Nat.find_min' hx ⟨hk,he⟩⟩⟩

end Turn

end Directions
