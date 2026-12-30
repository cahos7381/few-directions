module

public import Addenda.Incidence.TripleFormula

/-!
# A missing vertex invalidates a bounded number of parameters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

def miss (A : Finset ℂ) (f : ℂ → ℂ) := A.filter fun x => f x ∉ A

theorem hole_cost (hh : 0 < h) (hs : A ⊆ roots h) {f : ℂ → ℂ}
    (hf : ∀ a ∈ A, f a ∈ roots h) (hi : Set.InjOn f ↑A) :
    (miss A f).card ≤ h-A.card := by
  have ht : (roots h \ A).card = h-A.card := by rw [card_sdiff_of_subset hs,card_roots hh]
  rw [←ht]
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨ha,hv⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨hf a ha,hv⟩
  exact hi.mono (coe_subset.mpr (filter_subset ..))

theorem spin_root (hh : 0 < h) (he : Even h) (hp : p ∈ roots h) (hx : x ∈ roots h) :
    spin p x ∈ roots h := by
  rw [spin,mem_roots hh,div_pow,he.neg_pow,←pow_mul,mul_comm 3,pow_mul,(mem_roots hh).mp hx,
    (mem_roots hh).mp hp,one_pow,div_one]

theorem spin_cost (hh : 0 < h) (he : Even h) (hs : A ⊆ roots h) (hp : p ∈ roots h) :
    (miss A (spin p)).card ≤ 3*(h-A.card) := by
  have ht : (roots h \ A).card = h-A.card := by rw [card_sdiff_of_subset hs,card_roots hh]
  rw [←ht]
  apply card_le_mul_card_image_of_maps_to (f := spin p)
  · intro a ha
    obtain ⟨ha,hv⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨spin_root hh he hp (hs ha),hv⟩
  intro b _
  have hn : 0 ∉ A := fun hz => unit_ne (roots_unit hh (hs hz)) rfl
  refine (card_le_card ?_).trans (fibres (by decide : 0 < 3) hn (-(b*p)))
  intro a ha
  obtain ⟨ha,hv⟩ := mem_filter.mp ha
  rw [spin,div_eq_iff (unit_ne (roots_unit hh hp))] at hv
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,by rw [←hv,neg_neg]⟩

theorem rotate_cost (hh : 0 < h) (hs : A ⊆ roots h) (hv : v ∈ roots h) :
    (miss A (fun x => v*x)).card ≤ h-A.card :=
  hole_cost hh hs (fun _ ha => mul_mem_roots hh hv (hs ha))
    (fun _ _ _ _ he => mul_left_cancel₀ (unit_ne (roots_unit hh hv)) he)

theorem invert_cost (hh : 0 < h) (hs : A ⊆ roots h) (hv : v ∈ roots h) (hp : p ∈ roots h) :
    (miss A (fun x => v*(p/x))).card ≤ h-A.card := by
  apply hole_cost hh hs
  · intro x hx
    rw [div_eq_mul_inv]
    exact mul_mem_roots hh hv (mul_mem_roots hh hp (inv_mem_roots hh (hs hx)))
  intro x _ y _ he
  have ht := mul_left_cancel₀ (unit_ne (roots_unit hh hv)) he
  rw [div_eq_mul_inv,div_eq_mul_inv] at ht
  exact inv_injective (mul_left_cancel₀ (unit_ne (roots_unit hh hp)) ht)

end Triple

end Trace

end Directions
