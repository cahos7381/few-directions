module

public import Directions.Reduction.ChargeChart

/-!
# The central lines charge every noncentral point once
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

def spokes (V : Finset ℂ) (o : ℂ) := (V.erase o).image fun x => code (x-o)

def arm (V : Finset ℂ) (o d : ℂ) := (V.erase o).filter fun x => code (x-o) = d

def mass (V : Finset ℂ) (w : ℂ → ℕ) (o d : ℂ) := ∑ x∈arm V o d, w x

def opposed (V : Finset ℂ) (o : ℂ) :=
  ∀ x∈V, x ≠ o → ∃ y∈V, ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o)

theorem mem_arm : x∈arm V o d ↔ x∈V ∧ x≠o ∧ code (x-o)=d := by
  simp only [arm,mem_filter,mem_erase,and_assoc]
  tauto

theorem arm_nonempty (hd : d∈spokes V o) : (arm V o d).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem spokes_sub (ho : o∈V) : spokes V o ⊆ codes V := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  exact code_sub_mem (mem_erase.mp hx).2 ho (mem_erase.mp hx).1

theorem two_spokes (hn : ¬Collinear ℝ (V : Set ℂ)) (ho : o∈V) :
    2 ≤ (spokes V o).card := by
  obtain ⟨p,hp,q,hq,_,_,hpq,_⟩ := heavy_triangle hn (fun _ => 0)
  obtain ⟨x,hx,hxo⟩ : ∃ x∈V, x≠o := by
    by_cases h : p=o
    · exact ⟨q,hq,h ▸ hpq.symm⟩
    exact ⟨p,hp,h⟩
  obtain ⟨y,hy⟩ := off_line hn ho hxo.symm
  obtain ⟨hy,ht⟩ := mem_filter.mp hy
  have hyo : y≠o := by
    intro h
    exact ht (by simp [h,turn,det])
  refine one_lt_card.mpr ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨hxo,hx⟩),
    _,mem_image_of_mem _ (mem_erase.mpr ⟨hyo,hy⟩),?_⟩
  exact fun h => ht ((code_eq_iff_det (sub_ne_zero.mpr hxo) (sub_ne_zero.mpr hyo)).mp h)

theorem mass_total (ho : o∈V) (w : ℂ → ℕ) :
    (∑ d∈spokes V o, mass V w o d) + w o = ∑ x∈V, w x := by
  unfold mass arm
  rw [sum_fiberwise_of_maps_to (t:=spokes V o) (s:=V.erase o) (g:=fun x => code (x-o))
    (fun _ hx => mem_image_of_mem _ hx),sum_erase_add _ _ ho]

theorem arm_charge (hm : capacity V w M) (ho : o∈V) (hd : d∈spokes V o) :
    w o + mass V w o d ≤ M d := by
  have hd' := spokes_sub ho hd
  obtain ⟨hu,he⟩ := axis_spec hd'
  have h : o∉arm V o d := fun hh => (mem_arm.mp hh).2.1 rfl
  have hh (x : ℂ) (hx : x∈insert o (arm V o d)) :
      det (Occupancy.axis d) x = det (Occupancy.axis d) o := by
    rcases mem_insert.mp hx with rfl|hx
    · rfl
    obtain ⟨_,hne,hdx⟩ := mem_arm.mp hx
    exact level_eq hu hne (hdx.trans he.symm)
  rw [mass,← sum_insert h]
  refine hm d hd' _ (insert_subset ho (fun _ hx => (mem_arm.mp hx).1)) ?_
    (fun x hx y hy => (hh x hx).trans (hh y hy).symm)
  rw [card_insert_of_notMem h]
  exact Nat.succ_le_succ (card_pos.mpr (arm_nonempty hd))

theorem spoke_charge (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M) (ho : o∈V) :
    2*w o + (∑ d∈spokes V o, mass V w o d) ≤ ∑ d∈spokes V o, M d := by
  have hh := sum_le_sum (fun d hd => arm_charge hm ho hd)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (w o) (two_spokes hn ho)) _) hh

end Charge
end Directions
