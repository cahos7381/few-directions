/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticTangentBound
public import Lift30.Fields.ArithmeticTwinCaps

/-!
# The exact single-pole loss when the deficit exceeds two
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

theorem tangent_total (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : x∈Fu.ends h p) (hx : partner p x=x) : Fu.weight p (Fu.ends h p)≤10 := by
  have ht : ((Fu.ends h p).filter fun y => partner p y=y)⊆
      (hits h p).filter fun y => partner p y=y := by
    intro y hy
    obtain ⟨h,he⟩ := mem_filter.mp hy
    obtain ⟨hy,hz⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_hits.mpr ⟨hy,hz,?_⟩,he⟩
    exact fun hd => unit_ne (roots_unit hh hy) (neg_eq_self.mp (hd.symm.trans he))
  have hu' := (mem_filter.mp (ht (mem_filter.mpr ⟨hu,hx⟩))).1
  by_cases ha : exceptional h p
  · have h₁ := Fu.ends_gap hh hp ho
    have h₂ := exceptional_bound hh hp ho ha
    have h₃ := card_le_card ht
    unfold Fu.weight at *
    omega
  have hs : Fu.ends h p ⊆ hits h p := by
    intro y hy
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    refine mem_hits.mpr ⟨hy,hz,?_⟩
    intro hd
    have he := (Fu.diameter_iff (roots_unit hh hy) hp ho).mp hd
    have hc : code p∈Directions.roots h := by rw [code,←he,sq];exact mul_mem_roots hh hy hy
    exact ha (second_contact hh hp ho hu' hx hc)
  exact (Nat.add_le_add (card_le_card hs) (card_le_card ht)).trans
    (tangent_five hh hp ho hu' hx)

namespace Shape
variable (o : Shape h A p false)
include o

theorem single_order (he : (codes (cloud A p false)).card+s=2*(cloud A p false).card) :
    (Directions.roots h \ A).card+s=2+(A∩Fu.ends h p).card := by
  have hc := o.count
  have hj := o.card
  have hh := card_sdiff_add_card_eq_card o.sub
  rw [card_roots o.pos] at hh
  simp only [rim,extra,Bool.false_eq_true,ite_false,false_and] at hc hj
  omega

theorem solo_caps (he : (codes (cloud A p false)).card+s=2*(cloud A p false).card) :
    s≤4 ∧ (Directions.roots h \ A).card+s≤(if s≤2 then 9 else 7) := by
  have hd := o.single_order he
  have hj := o.card
  have hl := one_layer_external (o.clear.general o.off o.unit)
    (subset_insert ..) (mem_insert_self ..) o.off o.pos o.regular
  simp only [cloud,Bool.false_eq_true,ite_false] at he hj
  refine ⟨by omega,?_⟩
  split
  · have := o.old_count
    simp only [Bool.false_eq_true,ite_false] at this
    omega
  next hs =>
    have hc := contact_charge (o.clear.general o.off o.unit) (subset_insert ..)
      (mem_insert_self ..) o.off o.unit (fun _ hx => swap_ends o.pos o.off hx)
    have hu : Fu.ends h p \ A ⊆ Directions.roots h \ A :=
      sdiff_subset_sdiff (filter_subset ..) Subset.rfl
    have hk := card_le_card hu
    have hi := card_sdiff_add_card_inter (Fu.ends h p) A
    rw [inter_comm] at hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<((Fu.ends h p).filter fun x => partner p x=x).card by
      unfold Fu.weight at hc
      omega)
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have := tangent_total o.pos o.nonzero o.off hx ht
    omega

end Shape

def Caps (h : ℕ) (A : Finset ℂ) (p : ℂ) (d : Bool) (s : ℕ) : Prop :=
  if d then (s≤4 ∧ (Directions.roots h \ A).card+s+s%2≤8) ∨
    (s=6 ∧ A=Directions.roots h ∧ Twin.Valid h p)
  else s≤4 ∧ (Directions.roots h \ A).card+s≤(if s≤2 then 9 else 7)

theorem Shape.caps (o : Shape h A p d₀) (hb : Balance h A p d₀ s) : Caps h A p d₀ s := by
  have he := o.balance.mpr hb
  cases d₀
  · exact o.solo_caps he
  exact o.twin_caps he

end External

end Directions.BandGap.Lift.Drop.Gram.Window
