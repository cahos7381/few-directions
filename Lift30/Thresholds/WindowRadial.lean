/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowRange

/-!
# The origin forces many more directions on a circle with small phase fibres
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


def strip (P : Finset ℂ) (g : ℂ) := P \ cell P (φ g)
def band (P : Finset ℂ) (g : ℂ) := points P g / points P g

theorem times_inj {G : Type*} [CommGroup G] (v:G) : Function.Injective (v*·) :=
  mul_right_injective v

namespace Arc
variable (o : Arc P g)
include o

theorem inside (hx : x∈strip P g) : x∈P ∧ 0≤φ x ∧ φ x<φ g := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  exact ⟨ha,(o.bounds _ ha).1,lt_of_le_of_ne (o.bounds _ ha).2
    (fun he => hb (mem_cell.mpr ⟨ha,he⟩))⟩

theorem proj_inj : Set.InjOn (proj g) (strip P g) := by
  intro x hx y hy he
  obtain ⟨ha,hb,hc⟩ := o.inside hx
  obtain ⟨hd,he',hf⟩ := o.inside hy
  exact narrow o.step (o.unit _ ha) (o.unit _ hd) (by linarith) (by linarith) he

theorem band_le (hs : Small (points P g) (labels P g)) :
    (band P g).card+P.card ≤ (products P).card+2 := by
  have hh := hs.labels (square_bound (unit_ne o.step) _)
  exact (Nat.add_le_add_right (card_le_card hh) _).trans o.image_loss

omit o in
theorem in_band (hs : Small (points P g) (labels P g)) (hx : x∈P) : proj g x∈band P g :=
  hs.quotient (mem_image_of_mem _ hx)

theorem antipodal (ha : AntipodeFree P) (hs : Small (points P g) (labels P g))
    (hm : proj g (-1) ∈ band P g) :
    2*P.card ≤ (band P g).card + 2*(cell P (φ g)).card := by
  let Z := points (strip P g) g
  have hc : Z.card = (strip P g).card := card_image_of_injOn o.proj_inj
  have hi : Z ⊆ band P g := fun _ hz => hs.quotient
    (image_mono (proj g) (show strip P g ⊆ P from sdiff_subset) hz)
  let v := proj g (-1)
  have hj : Z.image (v*·) ⊆ band P g := image_subset_iff.mpr
    (fun _ hz => hs.mul hm (hi hz))
  have hd : Disjoint Z (Z.image (v*·)) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hx',hx''⟩ := o.inside hx
    obtain ⟨hu,hu',hu''⟩ := o.inside hu
    have hh : proj g (-u)=proj g x := (proj_neg (unit_ne (o.unit _ hu))).trans he
    have hne : -u=x := narrow o.step (by rw [norm_neg,o.unit _ hu]) (o.unit _ hx)
      (by rw [phase_neg (o.unit _ hu)];linarith)
      (by rw [phase_neg (o.unit _ hu)];linarith) hh
    exact ha _ hu (hne.symm ▸ hx)
  have ht := card_le_card (union_subset hi hj)
  rw [card_union_of_disjoint hd,card_image_of_injective _ (times_inj v),hc] at ht
  have hi : (strip P g).card+(cell P (φ g)).card=P.card :=
    card_sdiff_add_card_eq_card (show cell P (φ g)⊆P from fun _ hx => (mem_cell.mp hx).1)
  omega

theorem radial_escape (hs : Small (points P g) (labels P g))
    (hm : proj g (-1) ∉ band P g) : Disjoint (products P) (radial P) := by
  rw [disjoint_left]
  intro z hz hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨a,ha,b,hb,_,he⟩ := (mem_products o.unit).mp hz
  have hv := congrArg (proj g) he
  rw [proj_mul (unit_ne (o.unit _ ha)) (unit_ne (o.unit _ hb)),
    proj_neg (pow_ne_zero _ (unit_ne (o.unit _ hx))),proj_sq (unit_ne (o.unit _ hx)),pow_two] at hv
  have hi := hs.mul (in_band hs ha) (in_band hs hb)
  have hj := Small.inv (hs.mul (in_band hs hx) (in_band hs hx))
  have hk := hs.mul hi hj
  rw [hv,mul_inv_cancel_right] at hk
  exact hm hk

/-- Even if the end fibres have many points, an antipode-free arc below
the 5/2 threshold cannot accommodate every radial label. -/
theorem radial_bound (ha : AntipodeFree P) :
    5*P.card < 2*(halo P).card + 3*(cell P (φ g)).card + 14 := by
  by_contra! h
  have hu := card_le_card (show products P⊆halo P from subset_union_left ..)
  have ht := card_le_card (show cell P (φ g)⊆P from fun _ hx => (mem_cell.mp hx).1)
  have hs := o.small (by omega)
  have hc := o.band_le hs
  by_cases hm : proj g (-1)∈band P g
  · have := o.antipodal ha hs hm
    omega
  have he : (halo P).card=(products P).card+P.card := by
    rw [halo,card_union_of_disjoint (o.radial_escape hs hm),radial_card ha]
  have hl : (points P g).card ≤ (band P g).card := card_le_card
    (fun _ hx => hs.quotient hx)
  have := o.point_bound
  omega

end Arc

end Directions.BandGap.Lift.Drop.Gram.Window
