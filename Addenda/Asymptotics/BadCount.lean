module

public import Addenda.Asymptotics.BadDistinct

/-!
# Counting inequivalent tangent models on a fixed non-polygon axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

def family (h : ℕ) (u : ℂ) := (available h u).image (cl h u)

theorem cardinal (hh : 7 ≤ h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h) :
    2*(family h u).card + (blocked h (code u)).card = h := by
  have h₀ : 0 < h := by omega
  have ht (D) (hd : D ∈ family h u) :
      ((available h u).filter (fun x => cl h u x = D)).card = 2 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    have hr := (mem_sdiff.mp hy).1
    have he : (available h u).filter (fun x => cl h u x = cl h u y) = {y,-y} := by
      ext x
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hx,he⟩
        exact (iff_antipodes hh hv hu hp (mem_sdiff.mp hx).1 hr).mp he
      rintro (rfl|rfl)
      · exact ⟨hy,rfl⟩
      exact ⟨also h₀ hv hy,by rw [cl,cl,model_neg]⟩
    rw [he,Twin.pair_card (roots_unit h₀ hr)]
  have hm : Set.MapsTo (cl h u) ↑(available h u) ↑(family h u) := fun x hx => mem_image_of_mem _ hx
  have he := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl ht,sum_const,smul_eq_mul,mul_comm] at he
  rw [←he,available,card_sdiff_add_card_eq_card (show blocked h (code u) ⊆ roots h from filter_subset ..),
    card_roots h₀]

theorem included (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h) :
    (family h u : Set (Set (Finset ℂ))) ⊆
      Spectrum.classes (h+2) 4 (Spectrum.floorCount h + extra (roots h) (code u)) := by
  intro D hD
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
  exact build hh hv hu hp hx

end Tangencies

end Trace

end Directions
