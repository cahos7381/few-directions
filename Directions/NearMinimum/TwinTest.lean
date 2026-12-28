module

public import Directions.NearMinimum.TwinSecant

/-!
# The exact admissibility test for the two tangent intersections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Chord Apex

variable {h r : ℕ} {p x y : ℂ} {A : Finset ℂ}

theorem general_add (hg : General A) (hi : Set.InjOn (fan p) ↑A) :
    General (insert p A) := by
  have hcol (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hpx : p ≠ x) (hpy : p ≠ y)
      (hxy : x ≠ y) : ¬ Collinear ℝ ({p,x,y} : Set ℂ) :=
    fun he => hxy (hi hx hy ((collinear_iff_code hpx hpy).mp he))
  intro x hx0 y hy0 z hz0 hxy hxz hyz
  rcases mem_insert.mp hx0 with rfl | hx
  · exact hcol _ ((mem_insert.mp hy0).resolve_left hxy.symm)
      _ ((mem_insert.mp hz0).resolve_left hxz.symm) hxy hxz hyz
  rcases mem_insert.mp hy0 with rfl | hy
  · rw [Set.insert_comm]
    exact hcol _ hx _ ((mem_insert.mp hz0).resolve_left hyz.symm) hxy.symm hyz hxz
  rcases mem_insert.mp hz0 with rfl | hz
  · rw [Set.pair_comm y,Set.insert_comm]
    exact hcol _ hx _ hy hxz.symm hyz.symm hxy
  exact hg _ hx _ hy _ hz hxy hxz hyz

theorem secant_of_fan (ho : ‖p‖ ≠ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hn : x ≠ y) (he : fan p x = fan p y) : Through p x y := by
  have hpx : p ≠ x := fun e => ho (e.symm ▸ hx)
  have hpy : p ≠ y := fun e => ho (e.symm ▸ hy)
  have h := fan_chord hpx hpy hn he
  rw [code_chord hy hx hn.symm] at h
  have hp : partner p x = y := by
    rw [partner,h,neg_neg,mul_div_cancel_right₀ _ (unit_ne hx)]
  have h' := incidence hx hpx.symm
  rw [hp,mul_comm y x] at h'
  exact h'

theorem general_opposite (hh : 0 < h) (he : Even h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hi : Set.InjOn (fan p) ↑(roots h)) : General (config h p) := by
  have hu (t) (ht : t ∈ roots h) := roots_unit hh ht
  have hn (t) (ht : t ∈ roots h) : -t ∈ roots h := by rwa [mem_roots hh,he.neg_pow,←mem_roots hh]
  have ha (x) (hx : x ∈ roots h) : fan (-p) x ≠ fan (-p) p := by
    intro e
    have h₁ : -p ≠ x := fun h => ho (by rw [←norm_neg,h,hu _ hx])
    have h₂ : -p ≠ p := fun h => hp (neg_eq_self.mp h)
    have h₃ : x ≠ p := fun h => ho (h ▸ hu _ hx)
    have heq : fan p (-x) = fan p x := by
      rw [Filling.neg_fan,fan_chord h₁ h₂ h₃ e,fan,code_sub_swap]
    exact unit_ne (hu x hx) (neg_eq_self.mp (hi (hn _ hx) hx heq))
  apply general_add (Filling.general_fan hu hi)
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|hx
  · exact ((mem_insert.mp hy).resolve_right (fun hy => ha _ hy e.symm)).symm
  rcases mem_insert.mp hy with hyy|hy
  · rw [hyy] at e; exact (ha _ hx e).elim
  rw [←Filling.neg_fan,←Filling.neg_fan] at e
  exact neg_inj.mp (hi (hn _ hx) (hn _ hy) e)

structure Admissible (h r : ℕ) : Prop extends Short h r where
  even : Even h
  odd : Odd r
  avoid : h = 4*r → ¬3 ∣ h

theorem Admissible.valid (a : Admissible h r) : Valid h (pole h r) := by
  refine ⟨a.size,a.even,a.radius.ne',?_,a.contacts⟩
  apply general_opposite a.pos a.even (norm_pos_iff.mp (zero_lt_one.trans a.radius)) a.radius.ne'
  intro x hx y hy e
  by_contra hne
  exact no_secant a.toShort a.even a.odd a.avoid hx hy hne
    (secant_of_fan a.radius.ne' (roots_unit a.pos hx) (roots_unit a.pos hy) hne e)

theorem Short.valid_iff (a : Short h r) : Valid h (pole h r) ↔ Admissible h r := by
  exact ⟨fun v => ⟨a,v.even,a.odd v,a.avoid v⟩,Admissible.valid⟩

theorem Valid.canonical (v : Valid h p) :
    ∃ r, Admissible h r ∧ ∃ F : PlaneMap, (config h p).image F = config h (pole h r) := by
  obtain ⟨r,a,_,v',e⟩ := v.normal
  exact ⟨r,a.valid_iff.mp v',e⟩

end Twin

end Directions
