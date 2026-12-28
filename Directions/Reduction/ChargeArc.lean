module

public import Directions.Reduction.ChargeRays

/-!
# The mass on two central lines controls both complementary arcs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

variable {t : ℝ}

def insideCodes (D : Finset ℂ) (f : ℂ → ℝ) (d e : ℂ) :=
  D.filter fun k => f d < f k ∧ f k < f e

def outsideCodes (D : Finset ℂ) (f : ℂ → ℝ) (d e : ℂ) :=
  D.filter fun k => f k < f d ∨ f e < f k

theorem separates.arc_inside (hs : separates V t) (ho : o∈V) (hp : opposed V o)
    (hm : capacity V w M) (hd : d∈spokes V o) (he : e∈spokes V o)
    (hlt : chartAt t d < chartAt t e) :
    mass V w o d + mass V w o e ≤ 2*(∑ k∈insideCodes (codes V) (chartAt t) d e, M k) := by
  have hne : d≠e := ne_of_apply_ne _ hlt.ne
  have hcross (x : ℂ) (hx : x∈arm V o d) (y : ℂ) (hy : y∈arm V o e)
      (h : loc t o x * loc t o y < 0) :
      code (x-y) ∈ insideCodes (codes V) (chartAt t) d e :=
    mem_filter.mpr ⟨code_sub_mem (mem_arm.mp hx).1 (mem_arm.mp hy).1 (apart hne hx hy),
      between_aux hlt (hs.sign ho hne hx hy rfl) h⟩
  obtain ⟨hdp,hdn⟩ := hs.both ho hp hd
  obtain ⟨hep,hen⟩ := hs.both ho hp he
  have h₁ := hs.fan_budget ho hm hne (filter_subset ..) (filter_subset ..) hdp hen
    (hs.back_inj o e) (fun x hx y hy =>
      hcross x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (mul_neg_of_pos_of_neg (mem_filter.mp hx).2 (hs.back_neg ho hy)))
  have h₂ := hs.fan_budget ho hm hne (filter_subset ..) (filter_subset ..) hdn hep
    (hs.front_inj o e) (fun x hx y hy =>
      hcross x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (mul_neg_of_neg_of_pos (hs.back_neg ho hx) (mem_filter.mp hy).2))
  rw [← mass_split V w o t d,← mass_split V w o t e]
  unfold front back
  omega

theorem separates.arc_outside (hs : separates V t) (ho : o∈V) (hp : opposed V o)
    (hm : capacity V w M) (hd : d∈spokes V o) (he : e∈spokes V o)
    (hne : d≠e) :
    mass V w o d + mass V w o e ≤ 2*(∑ k∈outsideCodes (codes V) (chartAt t) d e, M k) := by
  have hcross (x : ℂ) (hx : x∈arm V o d) (y : ℂ) (hy : y∈arm V o e)
      (h : 0 < loc t o x * loc t o y) :
      code (x-y) ∈ outsideCodes (codes V) (chartAt t) d e :=
    mem_filter.mpr ⟨code_sub_mem (mem_arm.mp hx).1 (mem_arm.mp hy).1 (apart hne hx hy),
      beyond_aux (hs.sign ho hne hx hy rfl) h⟩
  obtain ⟨hdp,hdn⟩ := hs.both ho hp hd
  obtain ⟨hep,hen⟩ := hs.both ho hp he
  have h₁ := hs.fan_budget ho hm hne (filter_subset ..) (filter_subset ..) hdp hep
    (hs.front_inj o e) (fun x hx y hy =>
      hcross x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (mul_pos (mem_filter.mp hx).2 (mem_filter.mp hy).2))
  have h₂ := hs.fan_budget ho hm hne (filter_subset ..) (filter_subset ..) hdn hen
    (hs.back_inj o e) (fun x hx y hy =>
      hcross x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (mul_pos_of_neg_of_neg (hs.back_neg ho hx) (hs.back_neg ho hy)))
  rw [← mass_split V w o t d,← mass_split V w o t e]
  unfold front back
  omega

end Charge
end Directions
