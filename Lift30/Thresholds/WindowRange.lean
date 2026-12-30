/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowProject

/-!
# Extreme phases and the loss of n minus two labels under projection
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


theorem phase_zpow (hg : ‖g‖=1) (i : ℤ) : φ (g^i) = (i:ℝ)*φ g := by
  cases i with
  | ofNat i => simpa using phase_pow hg i
  | negSucc i =>
    have hv : ‖g^(i+1)‖=1 := by rw [norm_pow,hg,one_pow]
    rw [zpow_negSucc,←one_div,phase_div norm_one hv,phase_one,phase_pow hg]
    push_cast
    ring

theorem narrow (hg : ‖g‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h₁ : φ x-φ y < φ g) (h₂ : φ y-φ x < φ g)
    (he : proj g x=proj g y) : x=y := by
  obtain ⟨k,hk⟩ := (proj_eq (unit_ne hg) (unit_ne hx) (unit_ne hy)).mp he
  have ht := congrArg φ hk
  rw [phase_div hx hy,phase_zpow hg] at ht
  have hp : 0<φ g := by linarith
  have hk' : k=0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hu := mul_le_mul_of_nonneg_right (show (k:ℝ)≤-1 by exact_mod_cast
        (show k≤-1 by omega)) hp.le
      linarith
    have hu := mul_le_mul_of_nonneg_right (show (1:ℝ)≤k by exact_mod_cast
      (show 1≤k by omega)) hp.le
    linarith
  rw [hk',zpow_zero] at hk
  exact (div_eq_one_iff_eq (unit_ne hy)).mp hk

structure Arc (P : Finset ℂ) (g : ℂ) : Prop where
  unit : UnitSet P
  first : 1∈P
  last : g∈P
  pos : 0<φ g
  bounds : ∀ x∈P, 0≤φ x ∧ φ x≤φ g

def points (P : Finset ℂ) (g : ℂ) := P.image (proj g)
def labels (P : Finset ℂ) (g : ℂ) := (products P).image (proj g)

namespace Arc
variable (o : Arc P g)
include o

theorem step : ‖g‖=1 := o.unit _ o.last
theorem neq : g≠1 := by
  have := o.pos
  rintro rfl
  simp at this

theorem copied (hx : x∈P) (hn : x≠g) : g*x∈products P :=
  included o.unit o.last hx hn.symm

theorem image_loss : (labels P g).card + P.card ≤ (products P).card + 2 := by
  let S := (P.erase 1).erase g
  have hs : S.card+2=P.card := by
    have hg := card_erase_add_one (mem_erase.mpr ⟨o.neq,o.last⟩)
    have hi := card_erase_add_one o.first
    unfold S
    omega
  have hs' : S⊆P := (erase_subset ..).trans (erase_subset ..)
  have hl : S⊆products P := by
    intro x hx
    have hx' := (mem_erase.mp (mem_erase.mp hx).2).1
    have := included o.unit o.first (hs' hx) hx'.symm
    simpa using this
  have hsub : labels P g ⊆ ((products P)\S).image (proj g) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases hi : x∈S
    · have hx₀ := hs' hi
      have hn := (mem_erase.mp hi).1
      have hgx := o.copied hx₀ hn
      have he : proj g (g*x)=proj g x := by
        rw [proj_mul (unit_ne o.step) (unit_ne (o.unit _ hx₀)),proj_self _ (unit_ne o.step),
          one_mul (proj g x)]
      by_cases hj : g*x∈S
      · have hy := hs' hj
        have hv := o.copied hy (mem_erase.mp hj).1
        have hm : g*(g*x)∉S := by
          intro hh
          have h₁ := (o.bounds _ (hs' hh)).2
          rw [phase_mul o.step (o.unit _ hy),phase_mul o.step (o.unit _ hx₀)] at h₁
          linarith [o.pos,(o.bounds _ hx₀).1]
        exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hv,hm⟩,by
          rw [proj_mul (unit_ne o.step) (unit_ne (o.unit _ hy)),he,
            proj_self _ (unit_ne o.step),one_mul (proj g x)]⟩
      exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hgx,hj⟩,he⟩
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,hi⟩)
  have := (card_le_card hsub).trans card_image_le
  have := card_sdiff_add_card_eq_card hl
  omega

theorem point_bound :
    P.card ≤ (points P g).card + (cell P (φ g)).card := by
  let M := P\cell P (φ g)
  have h₁ := card_sdiff_add_card_eq_card (show cell P (φ g)⊆P from
    fun _ hx => (mem_cell.mp hx).1)
  have hm : M⊆P := sdiff_subset
  have hs : ∀ x∈M, 0≤φ x ∧ φ x<φ g := by
    intro x hx
    have h := o.bounds _ (hm hx)
    exact ⟨h.1,lt_of_le_of_ne h.2 (fun he => (mem_sdiff.mp hx).2
      (mem_cell.mpr ⟨hm hx,he⟩))⟩
  have hc : M.card≤(points P g).card := by
    refine card_le_card_of_injOn (proj g) (fun _ hx => mem_image_of_mem _ (hm hx)) ?_
    intro x hx y hy he
    exact narrow o.step (o.unit _ (hm hx)) (o.unit _ (hm hy))
      (by linarith [(hs _ hx).2,(hs _ hy).1])
      (by linarith [(hs _ hy).2,(hs _ hx).1]) he
  unfold M at *
  omega

theorem small (h : 2*(products P).card + 3*(cell P (φ g)).card + 14 ≤ 5*P.card) :
    Small (points P g) (labels P g) := by
  refine ⟨mem_image.mpr ⟨1,o.first,proj_one g⟩,?_,by
    have := o.image_loss
    have := o.point_bound
    omega⟩
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a*b,included o.unit ha hb (ne_of_apply_ne _ he),
    proj_mul (unit_ne (o.unit _ ha)) (unit_ne (o.unit _ hb))⟩

end Arc

end Directions.BandGap.Lift.Drop.Gram.Window
