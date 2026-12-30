/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterTips
/-!
# Small growth forces both endpoint sets into single orbits
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def ray (A : Finset ℂ) (x : ℂ) := (A.erase x).image (x*·)

theorem ray_card (hu : UnitSet A) (hx : x∈A) : (ray A x).card+1=A.card := by
  rw [ray,card_image_of_injective _ (show Function.Injective (x*·) from
    fun _ _ => mul_left_cancel₀ (unit_ne (hu _ hx))),card_erase_add_one hx]

theorem ray_sub (hu : UnitSet A) (hx : x∈A) : ray A x⊆products A :=
  image_subset_iff.mpr fun _ hy =>
    included hu hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm

theorem block (hu : UnitSet A) (hh : 0<h) (hy : y∈A) (hz : z∈A)
    (hy' : h+2<2*(tip A y h).card) (hz' : h+2<2*(tip A z h).card) :
    ∃ S⊆products A, S.card=h ∧ ∀ p∈S,p^h=(y*z)^h := by
  have hY := unit_ne (hu _ hy)
  have hZ := unit_ne (hu _ hz)
  by_cases he : y^h=z^h
  · refine ⟨products (tip A y h),?_,dense (hu _ hy) hh inter_subset_right hy',?_⟩
    · intro p hp
      obtain ⟨v,hv,w,hw,hne,rfl⟩ := (mem_products (tip_set hu)).mp hp
      exact included hu (tip_sub hv) (tip_sub hw) hne
    intro p hp
    obtain ⟨v,hv,w,hw,_,rfl⟩ := (mem_products (tip_set hu)).mp hp
    rw [mul_pow,mul_pow,((in_tip hh hY).mp hv).2,((in_tip hh hY).mp hw).2,he]
  refine ⟨tip A y h * tip A z h,?_,?_,?_⟩
  · intro p hp
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hp
    refine included hu (tip_sub hv) (tip_sub hw) ?_
    rintro rfl
    exact he (((in_tip hh hY).mp hv).2.symm.trans ((in_tip hh hZ).mp hw).2)
  · exact (tip_orbit hh hY).full_card (tip_orbit hh hZ) (tip_set hu)
      (tip_set hu) hh ⟨_,own_tip hu hh hy⟩ ⟨_,own_tip hu hh hz⟩ (by omega)
  intro p hp
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hp
  rw [mul_pow,mul_pow,((in_tip hh hY).mp hv).2,((in_tip hh hZ).mp hw).2]

/-- Choose a least populated orbit. A second coset must produce a product
orbit outside the translate by the chosen basepoint. -/
theorem EndPeriod.one_orbit (e : EndPeriod A B h) (hu : UnitSet A) (hv : UnitSet B)
    (ha : A.Nonempty) (hs : (fill A h).card+3<A.card+h)
    (hp : (products A).card+1<A.card+h) : InOrbit A h := by
  obtain ⟨x,hx,hmin⟩ := A.exists_min_image (fun x => (tip A x h).card) ha
  have h₁ (y : ℂ) (hy : y∈A) (hne : y^h≠x^h) : h+2<2*(tip A y h).card := by
    have := pair_hole_bound hu e.pos hx hy hne
    have : (tip A x h).card ≤ (tip A y h).card := hmin y hy
    omega
  suffices hs : ∀ y∈A,y^h=x^h from fun _ hy _ hz => (hs _ hy).trans (hs _ hz).symm
  intro y hy
  by_contra hne
  obtain ⟨z,hz,he⟩ := e.escapes hu hv hx hne
  have hz' : z^h≠x^h := by
    intro hh
    exact he _ hy (by rw [mul_pow,mul_pow,hh,mul_comm])
  obtain ⟨S,hsub,hcard,horb⟩ := block hu e.pos hy hz (h₁ _ hy hne) (h₁ _ hz hz')
  have hd : Disjoint (ray A x) S := by
    rw [disjoint_left]
    intro p hv hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact he _ (mem_erase.mp hw).2 (horb _ hp).symm
  have hi := card_le_card (union_subset (ray_sub hu hx) hsub)
  rw [card_union_of_disjoint hd,hcard] at hi
  have := ray_card hu hx
  omega

end Directions.BandGap.Lift.Drop.Gram.Three
