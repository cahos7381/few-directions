module

public import Directions.Occupancy.FiniteOdd

/-!
# Transferring the sign and all pair products to roots of unity

Use a single rational approximation on the two signed copies of the
product set. Injectivity there protects the distinction between +1
and -1 as well as all missing squares.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Signed

variable {A S H : Finset ℂˣ} {F : ℂˣ → ℂˣ}

theorem group_roots {N : ℕ} (hN : 0 < N) (h : coords H = roots N) :
    IsFiniteSubgroup H := by
  have he (x : ℂˣ) : x ∈ H ↔ (x : ℂ) ∈ roots N := by rw [← h,mem_coords]
  exact ⟨(he _).mpr (one_mem_roots hN),
    fun {_ _} hx hy => (he _).mpr (mul_mem_roots hN ((he _).mp hx) ((he _).mp hy)),
    fun {_} hx => (he _).mpr (by simpa using inv_mem_roots hN ((he _).mp hx))⟩

theorem into_roots (hs : UnitSet (coords S)) :
    ∃ (H : Finset ℂˣ) (F : ℂˣ → ℂˣ), IsFiniteSubgroup H ∧ S.image F ⊆ H ∧
      Set.InjOn F S ∧ (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → F (x*y) = F x * F y) := by
  obtain ⟨N,hN,f,hi,ht,hm⟩ := Approximation.model (coords S) hs
  obtain ⟨H,hH⟩ := exists_lift (P := roots N) (fun _ h => roots_unit hN h)
  have hex (x : ℂˣ) : ∃ u : ℂˣ, x ∈ S → (u : ℂ) = f x := by
    by_cases hx : x ∈ S
    · have h : f x ∈ roots N := (mem_roots hN).mpr (ht _ (mem_coords.mpr hx))
      exact ⟨Units.mk0 _ (unit_ne (roots_unit hN h)),fun _ => rfl⟩
    exact ⟨1,fun h => False.elim (hx h)⟩
  choose F hF using hex
  refine ⟨H,F,group_roots hN hH,image_subset_iff.mpr ?_,?_,?_⟩
  · intro x hx
    rw [← mem_coords,hH,hF x hx,mem_roots hN]
    exact ht _ (mem_coords.mpr hx)
  · intro x hx y hy he
    exact Units.ext (hi (mem_coords.mpr hx) (mem_coords.mpr hy)
      ((hF x hx).symm.trans ((congrArg Units.val he).trans (hF y hy))))
  intro x hx y hy hxy
  apply Units.ext
  rw [hF _ hxy,Units.val_mul,Units.val_mul,hF x hx,hF y hy,
    hm _ _ (hs _ (mem_coords.mpr hx)) (hs _ (mem_coords.mpr hy))]

structure SignedMap (A H : Finset ℂˣ) (F : ℂˣ → ℂˣ) : Prop where
  group : IsFiniteSubgroup H
  sub : A.image F ⊆ H
  one : F 1 = 1
  inj : Set.InjOn F (ambient (-1 : ℂˣ) A)
  mul : ∀ x ∈ A, ∀ y ∈ A, F (x*y) = F x * F y
  neg : ∀ z ∈ A*A, F (-z) = -F z

theorem signed_map (hu : UnitSet (coords A)) (h1 : 1 ∈ A) :
    ∃ (H : Finset ℂˣ) (F : ℂˣ → ℂˣ), SignedMap A H F := by
  let S := ambient (-1 : ℂˣ) A
  have hp : A*A ⊆ S := subset_union_left ..
  have hs : A ⊆ S := (subset_mul_left A h1).trans hp
  have hn {z : ℂˣ} (hz : z ∈ A*A) : -z ∈ S := by
    rw [← neg_one_mul]
    exact mem_union_right _ (mem_translate hz)
  have hunit (z : ℂˣ) (hz : z ∈ A*A) : ‖(z : ℂ)‖ = 1 := by
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_mul.mp hz
    rw [Units.val_mul,norm_mul,hu _ (mem_coords.mpr hu'),hu _ (mem_coords.mpr hv),one_mul]
  have hS : UnitSet (coords S) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rcases mem_union.mp hz with h|h
    · exact hunit _ h
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp h
    simpa using hunit y hy
  obtain ⟨H,F,hH,hsub,hi,hm⟩ := into_roots hS
  have ho := hs h1
  have he : (-1 : ℂˣ) ∈ S := hn ((subset_mul_left A h1) h1)
  have hf : F 1 = 1 := by
    have h := hm 1 ho 1 ho (by simpa)
    rw [one_mul] at h
    exact (mul_left_cancel ((mul_one _).trans h)).symm
  have hf' : F (-1) = -1 := by
    have h := hm _ he _ he (by simpa)
    rw [sign.sq,hf] at h
    have heq := (sign.roots _ 1 (h.symm.trans (one_mul _).symm)).resolve_left
      (fun h' => sign.ne (hi he ho (h'.trans hf.symm)))
    simpa using heq
  refine ⟨H,F,hH,(image_mono F hs).trans hsub,hf,hi,
    fun _ hx _ hy => hm _ (hs hx) _ (hs hy) (hp (mul_mem_mul hx hy)),?_⟩
  intro z hz
  simpa [hf'] using hm _ he z (hp hz) (by simpa using hn hz)

theorem SignedMap.free (hf : SignedMap A H F) (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A) :
    AntipodeFree (coords (A.image F)) := by
  apply to_free
  intro t ht hneg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv,he⟩ := mem_image.mp hneg
  have hp : A ⊆ A*A := subset_mul_left A h1
  have he' : v = -u := by
    apply hf.inj (mem_union_left _ (hp hv))
    · exact mem_union_right _ (mem_translate_iff.mpr ⟨_,hp hu,neg_one_mul _⟩)
    rw [he,hf.neg _ (hp hu),neg_one_mul]
  exact from_free ha u hu (by rwa [neg_one_mul,← he'])

theorem SignedMap.bound (hf : SignedMap A H F) :
    restricted (A.image F) ⊆ (restricted A).image F ∧
    (total (A.image F)).card ≤ (total A).card := by
  have he : restricted (A.image F) ⊆ (restricted A).image F := by
    intro z hz
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_restricted.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mul_mem_restricted hu hv (ne_of_apply_ne F hn),hf.mul _ hu _ hv⟩
  have hr : radii (A.image F) ⊆ (radii A).image F := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_radii.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,radial_mem hu,by rw [hf.neg _ (mul_mem_mul hu hu),hf.mul _ hu _ hu]⟩
  have hs : total (A.image F) ⊆ (total A).image F := by
    rw [total,total,image_union]
    exact union_subset_union he hr
  exact ⟨he,(card_le_card hs).trans card_image_le⟩

/-- No missing diagonal for an antipode-free set of at least 146 points
with at most twice its size minus three signed directions. -/
theorem circle_complete (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hn : 146 ≤ A.card)
    (hm : (total A).card+3 ≤ 2*A.card) : A*A = restricted A := by
  obtain ⟨H,F,hf⟩ := signed_map hu h1
  have hi : A*A ⊆ ambient (-1 : ℂˣ) A := subset_union_left ..
  have hc : (A.image F).card = A.card :=
    card_image_of_injOn (hf.inj.mono (coe_subset.mpr ((subset_mul_left A h1).trans hi)))
  have ho : 1 ∈ A.image F := mem_image.mpr ⟨_,h1,hf.one⟩
  have he := finite_complete (hf.free ha h1) ho
    (by have := hf.bound.2; omega) (by omega) hf.group hf.sub
  refine Subset.antisymm ?_ (restricted_subset _)
  intro z hz
  obtain ⟨u,hu',v,hv,rfl⟩ := mem_mul.mp hz
  have hh := he.subset (mul_mem_mul (mem_image_of_mem F hu') (mem_image_of_mem F hv))
  obtain ⟨y,hy,hy'⟩ := mem_image.mp (hf.bound.1 hh)
  have eq := hf.inj (hi (restricted_subset _ hy)) (hi (mul_mem_mul hu' hv))
    (hy'.trans (hf.mul _ hu' _ hv).symm)
  rwa [← eq]

end Phase

end Directions
