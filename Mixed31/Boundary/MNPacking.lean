/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNPair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Every successful pair reaches the enlarged neighbourhood at
the new scale. Given an output, the offset identifies the input and
all possible offsets lie in one of the small difference sets. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}
variable {p p' : ℂ × ℂ}

theorem good_conditions (hp : p∈good A T S t x) :
    p.1∈T ∧ p.2∈zone A S t x ∧ arrive t p∈A := by
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,ha⟩

theorem arrive_in_zone (h : Cover K u ρ D c m T) (ht : t≠0)
    (hp : p∈good A T h.S t x) : arrive t p∈zone A h.W (u^m*t) x := by
  obtain ⟨ha,hy,hz⟩ := good_conditions hp
  have he : (arrive t p-x)/(u^m*t)=(u^m)⁻¹*((p.2-x)/t+p.1) := by
    rw [show arrive t p-x=p.2-x+t*p.1 by unfold arrive;ring,
      show (p.2-x+t*p.1)/(u^m*t)=(u^m)⁻¹*((p.2-x+t*p.1)/t) by
        simp only [div_eq_mul_inv,mul_inv];ring,add_div,mul_div_cancel_left₀ _ ht]
  exact mem_zone.mpr ⟨hz,he.symm ▸ h.offsets _ ha _ (mem_zone.mp hy).2⟩

theorem arrival_difference (ht : t≠0) (hp : p∈good A T S t x) (hp' : p'∈good A T S t x)
    (he : arrive t p=arrive t p') : p.1-p'.1∈S-S := by
  have h₁ := (mem_zone.mp (good_conditions hp).2.1).2
  have h₂ := (mem_zone.mp (good_conditions hp').2.1).2
  refine Set.mem_sub.mpr ⟨_,h₂,_,h₁,?_⟩
  rw [←sub_div,div_eq_iff ht]
  unfold arrive at he
  linear_combination -he

theorem arrival_card (h : Cover K u ρ D c m T) (ht : t≠0) (A : Finset ℂ) (x y : ℂ) :
    ((good A T h.S t x).filter fun p => arrive t p=y).card ≤ (m+1)^c := by
  let F := (good A T h.S t x).filter fun p => arrive t p=y
  by_cases hf : F.Nonempty
  · obtain ⟨p,hp⟩ := hf
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine le_trans ?_ (h.pack p.1 (good_conditions hp).1)
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p' hp'
      obtain ⟨hp',he'⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨(good_conditions hp').1,
        arrival_difference ht hp hp' (he.trans he'.symm)⟩
    intro p₁ h₁ p₂ h₂ hh
    have hu := (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
    unfold arrive at hu
    rw [hh] at hu
    exact Prod.ext hh (add_right_cancel hu)
  change F.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp hf]

theorem packing (h : Cover K u ρ D c m T) (ht : t≠0) (A : Finset ℂ) (x : ℂ) :
    (T.card:ℝ)*num A h.S t x ≤
      ((m:ℝ)+1)^c * num A h.W (u^m*t) x + misses A T h.S t x := by
  rw [all_pairs]
  refine add_le_add_left ?_ _
  have hh : Set.MapsTo (arrive t) ↑(good A T h.S t x) ↑(zone A h.W (u^m*t) x) :=
    fun _ hp => arrive_in_zone h ht hp
  have hu : (good A T h.S t x).card ≤ (m+1)^c * (zone A h.W (u^m*t) x).card := by
    rw [card_eq_sum_card_fiberwise hh]
    refine (sum_le_sum fun y _ => arrival_card h ht A x y).trans_eq ?_
    rw [sum_const,smul_eq_mul,mul_comm]
  unfold num
  exact_mod_cast hu

end Directions.Critical.ComplexGap.Mixed.Neigh
