module

public import Addenda.Configurations.GenericAxis

/-!
# Recording a short relation by its three unmarked coefficients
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

def digit (A : Finset ℂ) (f : A → Fin 33) (x : ℂ) : ℤ :=
  if hx : x ∈ A then ((f ⟨x,hx⟩).val : ℤ)-16 else 0

def index (A : Finset ℂ) (f : A → Fin 33) :=
  (-(∑ x ∈ A, digit A f x)).toNat

theorem encode (ha : ∀ x ∈ A, -16 ≤ e x ∧ e x ≤ 16) :
    ∃ f : A → Fin 33, ∀ x ∈ A, digit A f x = e x := by
  let f : A → Fin 33 := fun x => ⟨(e x+16).toNat,by have := ha _ x.2;omega⟩
  refine ⟨f,fun x hx => ?_⟩
  simp [digit,hx,f]
  have := ha _ hx
  omega

theorem positive (hy : Y.card = m) (hn : ¬Dissociated Y m) :
    ∃ e : ℂ → ℤ, (∀ y ∈ Y, -16 ≤ e y ∧ e y ≤ 16) ∧ (∑ y ∈ Y, e y) = 0 ∧
    (∏ y ∈ Y, y ^ e y) ^ conductor = 1 ∧ ∃ y ∈ Y, 0 < e y := by
  by_contra! h
  apply hn
  refine ⟨hy,?_⟩
  intro e he hs hp
  apply (sum_eq_sum_iff_of_le (h e he hs hp)).mp
  simp [hs]

theorem identify (hy : ∀ i ∈ Y, -16 ≤ e i ∧ e i ≤ 16) (hs : (∑ i ∈ Y, e i) = 0)
    (hp : (∏ i ∈ Y, i ^ e i) ^ conductor = 1) (hx : x ∈ Y) (he : 0 < e x) :
    ∃ f : (Y.erase x) → Fin 33, let j := index (Y.erase x) f
    0 < j ∧ j ≤ 16 ∧ x ^ (j*conductor) = ((∏ i ∈ Y.erase x, i ^ digit (Y.erase x) f i)^conductor)⁻¹ := by
  obtain ⟨f,hf⟩ := encode (A := Y.erase x) (e := e) (fun _ h => hy _ (mem_erase.mp h).2)
  have hn := hy _ hx
  rw [←add_sum_erase _ _ hx] at hs
  have hk : index (Y.erase x) f = (e x).toNat := by
    rw [index,sum_congr rfl hf,show -(∑ i ∈ Y.erase x, e i) = e x by omega]
  refine ⟨f,?_⟩
  dsimp only
  rw [hk]
  refine ⟨by omega,by omega,?_⟩
  rw [pow_mul,←zpow_natCast x,Int.toNat_of_nonneg he.le,prod_congr rfl
    (show ∀ i ∈ Y.erase x, i ^ digit (Y.erase x) f i = i ^ e i from fun i hi => by rw [hf i hi])]
  rw [←mul_prod_erase _ _ hx,mul_pow] at hp
  exact eq_inv_of_mul_eq_one_left hp

end Quartic

end Trace

end Directions
