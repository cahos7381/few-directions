/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPoleField

/-!
# The least cyclic orbit is already admissible over the given field
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

variable {C : ℕ}

theorem closed_pow (hx : x≠0) (hu : ∀ z∈A, z≠0) (hs : ∀ z∈A, x*z∈A) :
    x^A.card=1 := by
  have hin := mul_right_injective₀ hx
  have he : A.image (x*·)=A := eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    (by rw [card_image_of_injective _ hin])
  apply mul_right_cancel₀ (show (∏ z∈A,z)≠0 from prod_ne_zero_iff.mpr hu)
  rw [one_mul,←prod_const,←prod_mul_distrib]
  have h : (∏ z∈A.image (x*·),z)=∏ z∈A,x*z := prod_image hin.injOn
  rw [←h,he]

theorem orbit_normal (hu : UnitSet P) (ho : InOrbit P t) (ht : 0<t) (ha : a∈P) :
    ∃ F : PlaneMap, F 0=0 ∧ P.image F⊆Directions.roots t := by
  have hn := unit_ne (hu _ ha)
  refine ⟨multiplyBy a⁻¹ (inv_ne_zero hn),by simp,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [multiplyBy_apply,mul_comm,←div_eq_mul_inv]
  exact quot_roots hu ht ho (div_mem_div hy ha)

theorem orbit_card (hu : UnitSet P) (ho : InOrbit P t) (ht : 0<t) (ha : a∈P) :
    P.card≤t := by
  obtain ⟨F,_,hs⟩ := orbit_normal hu ho ht ha
  simpa only [card_image_of_injective _ F.injective,card_roots ht] using card_le_card hs

theorem least_axes (hu : UnitSet P) (hn : P.Nonempty) (ht : 0<t) (ho : InOrbit P t)
    (hl : ∀ r : ℕ, 0<r → InOrbit P r → t≤r) (ha : System K u P) :
    ∀ z∈Directions.roots t, Axes K u z := by
  let V := (Directions.roots t).filter (Axes K u)
  have hh : P/P⊆V := by
    intro x hx
    refine mem_filter.mpr ⟨quot_roots hu ht ho hx,?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_div.mp hx
    exact ha.ratio _ hy _ hz
  have hv : V⊆Directions.roots t := filter_subset ..
  have he (x : ℂ) (hx : x∈V) : x^V.card=1 := by
    apply closed_pow (root_nz ht (hv hx)) (fun _ hz => root_nz ht (hv hz))
    intro z hz
    exact mem_filter.mpr ⟨mul_mem_roots ht (hv hx) (hv hz),
      Axes.mul ha.square (mem_filter.mp hx).2 (mem_filter.mp hz).2⟩
  have hm : InOrbit P V.card := by
    intro x hx y hy
    have h := he _ (hh (div_mem_div hx hy))
    rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit_ne (hu _ hy)))] at h
  have hs := hl V.card (card_pos.mpr ⟨1,hh (quot_identity hu hn)⟩) hm
  have heq := eq_of_subset_of_card_le hv (by rwa [card_roots ht])
  exact fun _ hx => (mem_filter.mp (show _∈V from heq.symm ▸ hx)).2

theorem Small.normalize (hc : Small P C) (hu : UnitSet P) (hp : Over K P) (hn : 5≤P.card) :
    ∃ t : ℕ, 0<t ∧ t≤C*P.card ∧ Admissible K t ∧
      ∃ F : PlaneMap, F 0=0 ∧ P.image F⊆Directions.roots t := by
  obtain ⟨r,hr,hs,ho⟩ := hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<P.card by omega)
  have hei : ∃ t, 0<t ∧ InOrbit P t := ⟨r,hr,ho⟩
  let t := Nat.find hei
  have hl (l : ℕ) (h : 0<l) (ho : InOrbit P l) : t≤l := Nat.find_min' hei ⟨h,ho⟩
  obtain ⟨ht,ho'⟩ := Nat.find_spec hei
  have hh := orbit_card hu ho' ht ha
  obtain ⟨u,hS⟩ := (real_parts hu hp hn).system hu (by omega)
  have hw := Complex.isPrimitiveRoot_exp t (by omega)
  exact ⟨t,ht,(hl _ hr ho).trans hs,adm_of_axes (by omega) hw
    (least_axes hu ⟨a,ha⟩ ht ho' hl hS _ ((mem_roots ht).mpr hw.pow_eq_one)),
    orbit_normal hu ho' ht ha⟩

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
