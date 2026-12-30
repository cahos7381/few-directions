module

public import Addenda.Asymptotics.SlopeCopyLabels

/-!
# A bounded torsion model keeps the full labelled multiplication table
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


variable {h : ℂ → ℝ} {U V : ℂ → ℂ}

theorem pair_turns (hc : ‖c‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    pair c (turns c) x y=x*y := by
  rw [pair,ray,ray,turns_point hc hx,turns_point hc hy]

theorem record.transport (o : record A (turns c) h) (hu : UnitSet A) (hc : c∈A) :
    ∃ V, Match A (ray 1 h) V := by
  have hn := hu _ hc
  have he (i) (hi : i∈A) (j) (hj : j∈A) := pair_turns hn (hu _ hi) (hu _ hj)
  have h₁ : ∀ x∈A,∀ y∈A,∀ u∈A,∀ v∈A,
      x*y=u*v ↔ ray 1 h x*ray 1 h y=ray 1 h u*ray 1 h v := by
    intro x hx y hy u hu v hv
    rw [←he x hx y hy,←he u hu v hv]
    exact o.equal (unit_ne hn) one_ne_zero hx hy hu hv
  obtain ⟨V,hV,hi⟩ := extend_prod h₁
  refine ⟨V,?_,hV,hi,?_⟩
  · intro x hx y hy he
    exact mul_right_cancel₀ (unit_ne hn) ((h₁ _ hx _ hc _ hy _ hc).mpr (by rw [he]))
  intro s hs t ht u hu h₁ h₂
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_mul.mp hs
  obtain ⟨k,hk,l,hl,rfl⟩ := mem_mul.mp ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hu
  rw [hV _ hi _ hj,hV _ hk _ hl,hV _ hx _ hy]
  rw [←he _ hi _ hj,←he _ hk _ hl] at h₁
  rw [←he _ hi _ hj,←he _ hx _ hy] at h₂
  rw [←he _ hi _ hj,←he _ hk _ hl,←he _ hx _ hy]
  exact o.triple (unit_ne hn) one_ne_zero hi hj hk hl hx hy h₁ h₂

theorem to_roots (hu : UnitSet A) (ha : A.Nonempty) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize A.card ∧
      ∃ U V : ℂ → ℂ,A.image U⊆roots N ∧ Match A U V := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨N,hN,hb,z,h⟩ := record_exists hu hc
  obtain ⟨V,hV⟩ := h.transport hu hc
  refine ⟨N,hN,hb,ray 1 (fractions N z),V,?_,hV⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  rw [ray,one_mul]
  exact point_root hN (z x)

theorem Match.image_eq (o : Match A U V) (hu : UnitSet A) (hv : UnitSet (A.image U)) :
    (products A).image V=products (A.image U) := by
  ext z
  rw [mem_image,mem_products hv]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := (mem_products hu).mp hs
    exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
      fun he => hne (o.inj hx hy he),(o.prod _ hx _ hy).symm⟩
  rintro ⟨x,hx,y,hy,hne,rfl⟩
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hy
  exact ⟨_,(mem_products hu).mpr ⟨u,hu',v,hv',fun he => hne (by rw [he]),rfl⟩,
    o.prod _ hu' _ hv'⟩

theorem to_full (hu : UnitSet A) : products A⊆A*A := by
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
  exact mul_mem_mul hx hy

end Turn.Copy

end Directions
