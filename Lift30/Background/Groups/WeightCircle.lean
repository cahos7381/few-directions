module

public import Lift30.Background.Groups.WeightBound

/-!
# Root-of-unity specialization of the quotient inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Turn Turn.Shapes Turn.Rim Turn.Neck
variable {A : Finset ℂˣ} {P S : Finset ℂ} {F : PlaneMap} {k a b n m N u v w h t : ℕ}

def parityCost (N : ℕ) := if Odd N then 1 else 2

theorem quotients (hp : 0<N) (hs : coords A⊆roots N) : coords (A/A)⊆roots N := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hr
  rw [mem_roots hp,Units.val_div_eq_div_val,div_pow,(mem_roots hp).mp (hs (mem_coords.mpr hx)),
    (mem_roots hp).mp (hs (mem_coords.mpr hy)),div_one]

theorem order_limit (hp : 0<N) (hs : coords A⊆roots N) : (A/A).card≤N := by
  simpa only [card_coords,card_roots hp] using card_le_card (quotients hp hs)

theorem cost_le (hp : 0<N) (hs : coords A⊆roots N) :
    (torsion A).card≤parityCost N := by
  unfold parityCost
  split
  · rename_i ho
    have h : torsion A⊆{1} := by
      intro z hz
      obtain ⟨hm,hz⟩ := mem_filter.mp hz
      have ht := (mem_roots hp).mp (quotients hp hs (mem_coords.mpr hm))
      have he : (z:ℂ)^2=1 := by rw [sq,←Units.val_mul,hz,Units.val_one]
      rw [mem_singleton]
      apply Units.ext
      rw [Units.val_one]
      rcases sq_eq_one_iff.mp he with h|h
      · exact h
      rw [h,ho.neg_one_pow] at ht
      norm_num at ht
    simpa using card_le_card h
  exact square_bound_units _ 1 fun _ hz => (mem_filter.mp hz).2

theorem presentation (hp : 0<N) (hf : FitsOrder P N) :
    ∃ A : Finset ℂˣ, coords A⊆roots N ∧ A.card=P.card ∧
      (restricted A).card=(lines P).card := by
  obtain ⟨F,hF⟩ := hf
  have hu : ∀ x∈P.image F, ‖x‖=1 := fun _ hx => roots_unit hp (hF hx)
  obtain ⟨A,hA⟩ := exists_lift hu
  refine ⟨A,hA.symm ▸ hF,by rw [←card_coords,hA,card_image_of_injective _ F.injective],?_⟩
  rw [←card_codes_units (by rwa [hA]),hA,card_codes_affine,card_lines]

end Pressure

end Directions
