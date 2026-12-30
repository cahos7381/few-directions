/-
Few Directions Project. Apache-2.0.
Adapted for the standalone proof of the fourteen-point theorem.
-/
module

public import Fourteen.Halving

/-!
# The fourth root in the two crossed sign classes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Fourteen

open Complex _root_.Fourteen.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q x y s t : ℂ} {h m : ℕ} {U : Finset ℂ}

variable {a b : ℂ}

abbrev sector (m : ℕ) (p s t : ℂ) := cell (hits (2*m) p) id (partner p) m s t

abbrev Plane (m : ℕ) (p a b : ℂ) :=
  Chart (hits (2*m) p) id (partner p) m (ray p (conj p)) (ray a b)

theorem swap_sector (d : Plane m p a b) (ho : ‖p‖ ≠ 1) (s t : ℂ) :
    (sector m p s t).card ≤ (sector m p t s).card := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := d.odd; omega
  apply card_le_card_of_injOn (partner p)
  · intro i hi
    obtain ⟨h,hx,hy⟩ := mem_cell.mp hi
    obtain ⟨h₁,h₂⟩ := swap_hit hh ho h
    exact mem_cell.mpr ⟨h₁,hy,by rw [h₂]; exact hx⟩
  exact d.hj.mono (coe_subset.mpr (show sector m p s t ⊆ hits (2*m) p from
    fun _ h => (mem_cell.mp h).1))

theorem last_pair (d : Plane m p a b) (ho : ‖p‖ ≠ 1)
    (hs : Sign s) (ht : Sign t) (hc : (sector m p s t).card = 3)
    (hs₁ : Spare (ray p (conj p)) (ray a b) m s t)
    (hs₂ : Spare (ray p (conj p)) (ray a b) m t s) :
    ∃ z ∈ roots (2*m), partner p z ∈ roots (2*m) ∧ z^m = -s ∧ (partner p z)^m = -t ∧
      (ray a b).Holds (s*z^2) (t*(partner p z)^2) := by
  have hm : 0 < m := by obtain ⟨k,hk⟩ := d.odd; omega
  let U := sector m p s t
  have hx (i) (hi : i ∈ U) : i^m = s := (mem_cell.mp hi).2.1
  have hy (i) (hi : i ∈ U) : (partner p i)^m = t := (mem_cell.mp hi).2.2
  have he (i) (hi : i ∈ U) := d.holds i (mem_cell.mp hi).1
  have hg (i) (hi : i ∈ U) := d.transformed hi
  obtain ⟨z,hz,hz',hv⟩ := hs₁.extra d.proper hm hc hs hx he hg
  have hz₀ : z ∉ U := fun hi => sign_distinct hs (hz'.symm.trans (hx z hi))
  have hf (i) (hi : i ∈ insert z U) : (ray p (conj p)).Holds i (partner p i) := by
    rcases mem_insert.mp hi with rfl|h
    · exact ray_holds (roots_unit (by omega) hz) ho
    exact he i h
  have hq (i) (hi : i ∈ insert z U) :
      ((ray a b).scale s t).Holds (i^2) ((partner p i)^2) := by
    rcases mem_insert.mp hi with rfl|h
    · exact hv _ (hf _ (mem_insert_self ..))
    exact hg i h
  have hj : Set.InjOn (partner p) ↑(insert z U) := by
    intro i hi j hj he'
    exact d.proper.inject (hf i hi) (he'.symm ▸ hf j hj)
  have hk : (insert z U).card = 4 := by rw [card_insert_of_notMem hz₀]; exact congrArg (·+1) hc
  have hp := (factors (y := id) hj hk d.moved d.proper d.mixed ht hs
    (fun i hi => ray_symm (hf i hi)) (fun i hi => Form.scale_iff.mpr
      (ray_symm (Form.scale_iff.mp (hq i hi))))).2
  rw [prod_insert hz₀] at hp
  have hw := hs₂.forced ht hy hc hp
  exact ⟨z,hz,sign_roots hm ht hw,hz',hw,Form.scale_iff.mp (hq z (mem_insert_self ..))⟩

theorem opposite (hm : Odd m) (hx : x ∈ roots (2*m)) (hy : y ∈ roots (2*m))
    (h₁ : (ray a b).Holds (x^(m+2)) (y^(m+2)))
    (h₂ : (ray a b).Holds (-x^(m+2)) (-y^(m+2))) : y = -x := by
  have h : 0 < 2*m := by obtain ⟨k,hk⟩ := hm; omega
  have hn : -x ∈ roots (2*m) := by
    rw [mem_roots h, (even_two_mul m).neg_pow, (mem_roots h).mp hx]
  have ho : Odd (m+2) := hm.add_even (by decide)
  apply injective_power h (twice_coprime hm) hy hn
  rw [ho.neg_pow]
  rw [ray_iff] at h₁ h₂
  linear_combination (h₂ - h₁)/2

theorem diameter_iff (hx : ‖x‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    partner p x = -x ↔ x^2 = p / conj p := by
  have hn : conj p ≠ 0 := by simpa using hp
  rw [eq_div_iff hn]
  constructor
  · intro h
    have he := through_partner hx ho
    rw [h, Through] at he
    linear_combination -he
  intro he
  apply Through.partner_eq _ hx ho
  unfold Through
  linear_combination -he

theorem reflected (hp : p ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (he : Through p x y) :
    Through p ((p/conj p)/x) ((p/conj p)/y) := by
  have hn : conj p ≠ 0 := by simpa using hp
  let u := p/conj p
  have hu : u * conj p = p := div_mul_cancel₀ _ hn
  change p + (u/x)*(u/y)*conj p = u/x+u/y
  unfold Through at he
  field_simp
  linear_combination u*he + (u - x*y)*hu

theorem ends_gap (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (ends h p).card ≤ (hits h p).card + 2 := by
  let D := (ends h p).filter fun x => partner p x = -x
  have hd : D.card ≤ 2 := by
    apply Form.line_zero (x := id) (a := 1) (b := -(p/conj p)) one_ne_zero
      (by decide) Function.injective_id.injOn
    intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    have hr := roots_unit hh (mem_filter.mp h).1
    rw [id_eq, one_mul, (diameter_iff hr hp ho).mp hx, add_neg_cancel]
  have ht : ends h p ⊆ hits h p ∪ D := by
    intro x hx
    by_cases he : partner p x = -x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
    obtain ⟨hr,hy⟩ := mem_filter.mp hx
    exact mem_union_left _ (mem_hits.mpr ⟨hr,hy,he⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add_left hd _))

end Fourteen
