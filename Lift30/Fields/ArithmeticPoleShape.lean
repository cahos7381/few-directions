/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticContact

/-!
# A general-position test for one or two poles of a punctured polygon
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



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

def cloud (A : Finset ℂ) (p : ℂ) (d : Bool) : Finset ℂ :=
  if d then insert (-p) (insert p A) else insert p A

def rim (A : Finset ℂ) (d : Bool) : Finset ℂ :=
  if d then A∪A.image (-·) else A

def extra (h : ℕ) (p : ℂ) (d : Bool) : ℕ :=
  if d=true ∧ code p∉Directions.layer h (-1) then 1 else 0

def safe (A : Finset ℂ) (p : ℂ) : Prop :=
  ∀ x∈A, partner p x∈A → partner p x=x

theorem safe_of_general (hg : General P) (hs : A⊆P) (hp : p∈P)
    (ho : ‖p‖≠1) (hu : UnitSet A) : safe A p :=
  fun _ hx h => by_contra fun e => partner_missing hg hs hp (fun hx => ho (hu _ hx)) hu hx e h

theorem safe.injective (ha : safe A p) (ho : ‖p‖≠1) (hu : UnitSet A) :
    Set.InjOn (fan p) (A:Set ℂ) := by
  intro x hx y hy e
  by_contra hne
  have hp := (Twin.secant_of_fan ho (hu _ hx) (hu _ hy) hne e).partner_eq (hu _ hx) ho
  exact hne ((ha _ hx (by rwa [hp])).symm.trans hp)

theorem safe.general (ha : safe A p) (ho : ‖p‖≠1) (hu : UnitSet A) :
    General (insert p A) := Filling.general_fan hu (ha.injective ho hu)

theorem back_axis (hp : p≠0) : fan (-p) p=code p := by
  rw [fan,code_sub_swap,pole_code hp]

/-- The old secants to each pole must miss one endpoint.
With two poles the line through them must also avoid the rim. -/
structure Shape (h : ℕ) (A : Finset ℂ) (p : ℂ) (d : Bool) : Prop where
  pos : 0<h
  sub : A⊆Directions.roots h
  dense : h+2<2*A.card
  nonzero : p≠0
  off : ‖p‖≠1
  clear : safe A p
  back : d=true → Even h ∧ safe A (-p) ∧ ∀ x∈A, fan (-p) x≠code p

namespace Shape
variable (o : Shape h A p d₀)
include o

theorem regular : OneLayer A h := OneLayer.of_dense o.pos o.sub o.dense
theorem unit : UnitSet A := fun _ hx => roots_unit o.pos (o.sub hx)
theorem left : p∉A := fun hx => o.off (o.unit _ hx)
theorem right_off : ‖-p‖≠1 := by rw [norm_neg];exact o.off
theorem right : -p∉insert p A :=
  fun hx => (mem_insert.mp hx).elim (fun h => o.nonzero (neg_eq_self.mp h))
    (fun hy => o.right_off (o.unit _ hy))

theorem general : General (cloud A p d₀) := by
  have hg := o.clear.general o.off o.unit
  unfold cloud
  split
  next hd =>
    obtain ⟨_,hs,ha⟩ := o.back hd
    apply Twin.general_add hg
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl|hx
    · rw [back_axis o.nonzero] at e
      exact ((mem_insert.mp hy).resolve_right (fun hy => ha _ hy e.symm)).symm
    rcases mem_insert.mp hy with h|hy
    · rw [h,back_axis o.nonzero] at e
      exact (ha _ hx e).elim
    exact hs.injective o.right_off o.unit hx hy e
  exact hg

theorem card : (cloud A p d₀).card=A.card+(if d₀ then 2 else 1) := by
  unfold cloud
  split <;> simp [o.right,o.left,Nat.add_assoc]

theorem rim_roots : rim A d₀⊆Directions.roots h := by
  unfold rim
  split
  next hd =>
    apply union_subset o.sub
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mem_roots o.pos,(o.back hd).1.neg_pow]
    exact (mem_roots o.pos).mp (o.sub hy)
  exact o.sub

theorem old_count : (A∩Fu.ends h p).card≤(if d₀ then 6 else 7) := by
  have hg := o.general
  unfold cloud at hg
  split
  next hd =>
    rw [ite_eq_left hd] at hg
    exact six hg ((subset_insert ..).trans (subset_insert ..))
      (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..) o.nonzero o.off o.pos o.sub
  next hd =>
    rw [ite_eq_right hd] at hg
    exact seven hg (subset_insert ..) (mem_insert_self ..) o.nonzero o.off o.pos o.sub

end Shape

end External

end Directions.BandGap.Lift.Drop.Gram.Window
