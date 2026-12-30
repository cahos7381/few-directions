/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowRadial

/-!
# Lifting a bounded range of phases to ratios of chord products
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def pool (P : Finset ℂ) := P*P / (P*P)
def kernel (P : Finset ℂ) (g : ℂ) :=
  (pool P).filter (fun x => φ x=0 ∧ proj g x∈band P g)

structure Short (P : Finset ℂ) (g : ℂ) : Prop extends Arc P g where
  short : Small (points P g) (labels P g)

theorem in_pool (o : Arc P g) (hx : x∈P) : x∈pool P := by
  exact mem_div.mpr ⟨_,mul_mem_mul hx o.first,_,mul_mem_mul o.first o.first,by simp⟩

theorem pool_unit (hu : UnitSet P) : UnitSet (pool P) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hx
  rw [norm_div,unit_mul hu hu _ ha,unit_mul hu hu _ hb,div_one]

theorem pool_axes (hs : System K u P) (hx : x∈pool P) : Axes K u x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp hx
  exact hs.product ha hb

namespace Short
variable (o : Short P g)
include o

theorem in_band (hx : x∈P) : proj g x∈band P g := Arc.in_band o.short hx

theorem band_one : (1:Cylinder g)∈band P g := o.short.quotient o.short.one

theorem rep (hx : ‖x‖=1) (hc : proj g x∈band P g)
    (hl : 0≤φ x) (hr : φ x<φ g) : x∈pool P := by
  have hh := o.short.labels (square_bound (unit_ne o.step) _) hc
  obtain ⟨z,hz,he⟩ := mem_image.mp hh
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_products o.unit).mp hz
  have hu : ‖a*b‖=1 := by rw [norm_mul,o.unit _ ha,o.unit _ hb,one_mul]
  obtain ⟨k,hk⟩ := (proj_eq (unit_ne o.step) (unit_ne hu) (unit_ne hx)).mp he
  have hp := congrArg φ hk
  rw [phase_div hu hx,phase_mul (o.unit _ ha) (o.unit _ hb),phase_zpow o.step] at hp
  have hk₀ : 0≤k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show (k:ℝ)≤-1 by exact_mod_cast
      (show k≤-1 by omega)) o.pos.le
    linarith [(o.bounds _ ha).1,(o.bounds _ hb).1]
  have hk₂ : k≤2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show (3:ℝ)≤k by exact_mod_cast
      (show 3≤k by omega)) o.pos.le
    linarith [(o.bounds _ ha).2,(o.bounds _ hb).2,o.pos]
  have hg : g^k ∈ P*P := by
    interval_cases k
    · simpa using mul_mem_mul o.first o.first
    · simpa using mul_mem_mul o.first o.last
    simpa [zpow_ofNat,pow_two] using mul_mem_mul o.last o.last
  exact mem_div.mpr ⟨_,mul_mem_mul ha hb,_,hg,by rw [←hk,div_div_cancel₀ (unit_ne hu)]⟩

theorem kernel_mem (hx : ‖x‖=1) (hc : proj g x∈band P g) (he : φ x=0) :
    x∈kernel P g :=
  mem_filter.mpr ⟨o.rep hx hc he.ge (by rw [he];exact o.pos),he,hc⟩

theorem kernel_pos : 0<(kernel P g).card :=
  card_pos.mpr ⟨1,o.kernel_mem norm_one (o.in_band o.first) phase_one⟩

theorem kernel_eq : kernel P g=roots (kernel P g).card := by
  have hu : UnitSet (kernel P g) := fun _ hz => pool_unit o.unit _ (mem_filter.mp hz).1
  apply eq_of_subset_of_card_le _ (by rw [card_roots o.kernel_pos])
  intro x hx
  rw [mem_roots o.kernel_pos]
  apply power_fix hu (unit_ne (hu _ hx))
  intro y hy
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hy
  apply o.kernel_mem (by rw [norm_mul,hu _ hx,hu _ hy,one_mul])
  · rw [proj_mul (unit_ne (hu _ hx)) (unit_ne (hu _ hy))]
    exact o.short.mul h₂ h₄
  rw [phase_mul (hu _ hx) (hu _ hy),h₁,h₃,zero_add]

theorem root (hx : x∈roots (kernel P g).card) : x∈pool P ∧ φ x=0 ∧ proj g x∈band P g :=
  mem_filter.mp (show x∈kernel P g by rwa [o.kernel_eq])

end Short

end Directions.BandGap.Lift.Drop.Gram.Window
