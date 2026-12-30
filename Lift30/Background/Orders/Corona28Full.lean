module

public import Lift30.Background.Orders.Corona28Strip

/-!
# Product saturation and lifting one phase class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P A B S T : Finset ℂ} {h k : ℕ} {x y a b : ℂ}

theorem power_unit (hu : UnitSet A) (h : ℕ) : UnitSet (A.image (·^h)) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [norm_pow,hu _ ha,one_pow]

theorem singleton_unit (ha : ‖a‖=1) (h : ℕ) : UnitSet {a^h} := by
  intro z hz
  rw [mem_singleton.mp hz,norm_pow,ha,one_pow]

theorem InOrbit.subset (ha : a∈A) (ho : InOrbit A h) (hh : 0<h) :
    A ⊆ lift h {a^h} :=
  fun _ hx => (mem_lift hh).mpr (mem_singleton.mpr (ho _ hx _ ha))

theorem InOrbit.full (ho : InOrbit A h) (hp : InOrbit B h)
    (hu : UnitSet A) (hv : UnitSet B) (hh : 0<h) (ha : a∈A) (hb : b∈B)
    (hs : h<A.card+B.card) : A*B = lift h {(a*b)^h} := by
  apply Subset.antisymm ((ho.mul hp).subset (mul_mem_mul ha hb) hh)
  intro z hz
  have he := mem_singleton.mp ((mem_lift hh).mp hz)
  have hz' : z≠0 := by
    intro hzero
    rw [hzero,zero_pow hh.ne'] at he
    exact (pow_ne_zero _ (mul_ne_zero (unit_ne (hu _ ha)) (unit_ne (hv _ hb)))) he.symm
  have hi : Function.Injective (fun x : ℂ => z/x) := by
    intro x y he
    simp only [div_eq_mul_inv] at he
    exact inv_injective (mul_left_cancel₀ hz' he)
  by_contra hn
  have hd : Disjoint A (B.image (fun x : ℂ => z/x)) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hw'
    exact hn (mem_mul.mpr ⟨_,hw,v,hv',div_mul_cancel₀ _ (unit_ne (hv _ hv'))⟩)
  have hs' : A ∪ B.image (fun x : ℂ => z/x) ⊆ lift h {a^h} := by
    refine union_subset (ho.subset ha hh) (image_subset_iff.mpr ?_)
    intro v hv'
    rw [mem_lift hh,mem_singleton,div_pow,he,mul_pow,hp _ hv' _ hb]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (unit_ne (hv _ hb)))
  have hc := card_le_card hs'
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi,
    card_lift hh (singleton_unit (hu _ ha) _),card_singleton,one_mul] at hc
  omega

theorem InOrbit.full_card (ho : InOrbit A h) (hp : InOrbit B h)
    (hu : UnitSet A) (hv : UnitSet B) (hh : 0<h) (ha : A.Nonempty) (hb : B.Nonempty)
    (hs : h<A.card+B.card) : (A*B).card = h := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  rw [ho.full hp hu hv hh ha hb hs,card_lift hh
    (singleton_unit (unit_mul hu hv _ (mul_mem_mul ha hb)) _),card_singleton,one_mul]

/-- Completing each occupied h-orbit. -/
def fill (P : Finset ℂ) (h : ℕ) := lift h (P.image (·^h))

theorem in_fill (hh : 0<h) : x∈fill P h ↔ ∃ y∈P, y^h=x^h := by
  rw [fill,mem_lift hh,mem_image]

theorem fill_sub (hh : 0<h) (P : Finset ℂ) : P ⊆ fill P h :=
  fun x hx => (in_fill hh).mpr ⟨x,hx,rfl⟩

theorem fill_card (hu : UnitSet P) (hh : 0<h) :
    (fill P h).card = (P.image (·^h)).card*h :=
  card_lift hh (power_unit hu _)

theorem InOrbit.filled (ho : InOrbit A h) (hh : 0<h) (ha : a∈A) :
    fill A h = lift h {a^h} := by
  ext z
  rw [in_fill hh,mem_lift hh,mem_singleton]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [←he,ho _ hx _ ha]
  exact fun he => ⟨_,ha,he.symm⟩

theorem InOrbit.filled_card (ho : InOrbit A h) (hu : UnitSet A) (hh : 0<h) (ha : A.Nonempty) :
    (fill A h).card = h := by
  obtain ⟨a,ha⟩ := ha
  rw [ho.filled hh ha,card_lift hh (singleton_unit (hu _ ha) _),card_singleton,one_mul]

end Directions.Corona
