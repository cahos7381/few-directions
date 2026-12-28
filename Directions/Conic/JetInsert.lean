module

public import Directions.Conic.JetFill

/-!
# A coordinate-free extension criterion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def slack (P : Finset ℂ) := (lines P).card-(P.card-1)
def grows (P : Finset ℂ) (q : ℂ) := General (insert q P) ∧ codes (insert q P)=codes P

theorem insert_guard (hp : General P) (hq : q∉P)
    (hi : Set.InjOn (fun x => code (x-q)) ↑P) : General (insert q P) := by
  have h (x : ℂ) (hx : x∈P) (y : ℂ) (hy : y∈P) (hne : x≠y) :
      ¬Collinear ℝ ({q,x,y} : Set ℂ) := by
    rw [collinear_iff_code (ne_of_mem_of_not_mem hx hq).symm (ne_of_mem_of_not_mem hy hq).symm]
    exact fun he => hne (hi hx hy he)
  intro x hx y hy z hz hxy hxz hyz
  rcases mem_insert.mp hx with rfl|hx₀
  · exact h _ ((mem_insert.mp hy).resolve_left hxy.symm) _
      ((mem_insert.mp hz).resolve_left hxz.symm) hyz
  rcases mem_insert.mp hy with rfl|hy₀
  · rw [Set.insert_comm]
    exact h _ hx₀ _ ((mem_insert.mp hz).resolve_left hyz.symm) hxz
  rcases mem_insert.mp hz with rfl|hz₀
  · rw [Set.pair_comm y z,Set.insert_comm]
    exact h _ hx₀ _ hy₀ hxy
  exact hp _ hx₀ _ hy₀ _ hz₀ hxy hxz hyz

theorem grows_iff (hp : General P) (hq : q∉P) :
    grows P q ↔ ∀ x∈P,accepts P q x := by
  constructor
  · rintro ⟨hg,hs⟩ x hx
    have hn := ne_of_mem_of_not_mem hx hq
    refine ⟨hs ▸ code_sub_mem (mem_insert_of_mem hx) (mem_insert_self ..) hn,?_⟩
    intro y hy he
    exact hg.fan_injective (mem_insert_self ..) (subset_insert ..) hq hy hx he
  intro h
  refine ⟨insert_guard hp hq (fun x hx y hy he => (h y hy).2 x hx he),?_⟩
  apply Subset.antisymm _ (codes_mono (subset_insert ..))
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
  rcases mem_insert.mp hx with rfl | hx₀
  · rw [code_sub_swap]
    exact (h y ((mem_insert.mp hy).resolve_left hne.symm)).1
  rcases mem_insert.mp hy with rfl | hy₀
  · exact (h x hx₀).1
  exact code_sub_mem hx₀ hy₀ hne

theorem hits_affine (L : PlaneMap) (hq : q∉P) :
    hits (P.image L) (L q)=(hits P q).image L := by
  ext y
  simp only [mem_hits,mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,(affine_accept L hq hx).mp h⟩,rfl⟩
  rintro ⟨x,⟨hx,h⟩,rfl⟩
  exact ⟨⟨x,hx,rfl⟩,(affine_accept L hq hx).mpr h⟩

theorem threshold (hp : General P) (hq : q∉P)
    (hh : 2*slack P < (hits P q).card) : grows P q := by
  obtain ⟨L,hl⟩ := shear_separates (insert q P)
  rw [image_insert] at hl
  have hr : Regular (P.image L) :=
    ⟨hp.image_affine L,hl.mono (coe_subset.mpr (subset_insert ..))⟩
  have he : ∀ y∈P.image L,(L q).re≠y.re := by
    intro y hy h
    have hn := hl (mem_insert_self ..) (mem_insert_of_mem hy) h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hq ((L.injective hn).symm ▸ hx)
  rw [grows_iff hp hq]
  have hu : 2*deficit (P.image L)<(hits (P.image L) (L q)).card := by
    rw [deficit,Turn.slope_count hr,card_lines_affine,card_image_of_injective _ L.injective,
      hits_affine L hq,card_image_of_injective _ L.injective]
    exact hh
  exact fun x hx => (affine_accept L hq hx).mp (fill hr he hu _ (mem_image_of_mem _ hx))

end Jet

end Directions
