/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuPole

/-!
# The two missing roots determine an extra diameter
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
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

theorem select_three (d : Plane m p a b) (ho : ‖p‖ ≠ 1)
    (hc : (hits (2*m) p).card = 14) :
    ∃ s t : ℂ, Sign s ∧ Sign t ∧ (sector m p s t).card = 3 ∧
      Spare (ray p (conj p)) (ray a b) m s t ∧ Spare (ray p (conj p)) (ray a b) m t s := by
  have h₁ : Sign 1 := Or.inl rfl
  have h₂ : Sign (-1) := Or.inr rfl
  have h := cut (by obtain ⟨k,hk⟩ := d.odd; omega) d.hy
  have h₃ := d.seven h₁
  have h₄ := d.seven h₂
  have h₅ := d.four h₁ h₁
  have h₆ := d.four h₂ h₁
  have h₇ := d.split 1
  have h₈ := d.split (-1)
  have h₉ : (cell (hits (2*m) p) id (partner p) m 1 (-1)).card ≤
      (cell (hits (2*m) p) id (partner p) m (-1) 1).card := swap_sector d ho 1 (-1)
  have h₁₀ := d.four h₂ h₂
  by_cases he : (cell (hits (2*m) p) id (partner p) m 1 1).card = 3
  · have hsp := d.spare h₁ h₁ (by omega)
    exact ⟨1,1,h₁,h₁,he,hsp,hsp⟩
  refine ⟨-1,1,h₂,h₁,?_,d.spare h₂ h₁ ?_,d.spare h₁ h₂ ?_⟩
  · unfold sector
    omega
  · rw [neg_neg]
    omega
  omega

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

theorem fourteen_forces_diameter (hm : Odd m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : (hits (2*m) p).card = 14) :
    ∃ x ∈ ends (2*m) p, partner p x = -x := by
  obtain ⟨a,b,d,hr⟩ := hit_chart hm hp ho (by omega)
  obtain ⟨s,t,hs,ht,hc',h₁,h₂⟩ := select_three d ho hc
  obtain ⟨z,hz,hw,hs',ht',hv⟩ := last_pair d ho hs ht hc' h₁ h₂
  refine ⟨z,mem_filter.mpr ⟨hz,hw⟩,opposite hm hz hw (hr _ hz _ hw ?_) ?_⟩
  · exact through_partner (roots_unit (by obtain ⟨k,hk⟩ := hm; omega) hz) ho
  simp only [pow_add, hs', ht', neg_mul, neg_neg]
  exact hv

theorem twice_nondiameter (hm : Odd m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (hits (2*m) p).card ≤ 13 := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := hm; omega
  have he := (ends_sample hh hp ho).twice hm
  have hi : hits (2*m) p ⊆ ends (2*m) p := fun _ h =>
    mem_filter.mpr ⟨(mem_hits.mp h).1,(mem_hits.mp h).2.1⟩
  by_contra! h
  have hc := card_le_card hi
  obtain ⟨x,hx,hx'⟩ := fourteen_forces_diameter hm hp ho (by omega)
  have ht := eq_of_subset_of_card_le hi (by omega)
  rw [← ht] at hx
  exact (mem_hits.mp hx).2.2 hx'

end Directions.BandGap.Lift.Fu
