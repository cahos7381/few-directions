/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPairEnds

/-!
# The aligned and unaligned three-phase alternatives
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



theorem orbit_powers (ho : InOrbit A h) : (powers A h).card≤1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact ho _ hx' _ hy'

theorem dense_orbit (hu : UnitSet A) (hh : 0<h) (ho : InOrbit A h) (hn : A.Nonempty)
    (hd : h+2<2*A.card) : (products A).card=h := by
  obtain ⟨x,hx⟩ := hn
  exact Gram.dense (hu _ hx) hh (fun y hy =>
    (mem_layer hh (unit_ne (hu _ hx))).mpr (ho _ hy _ hx)) hd

namespace Middle
variable (o : Middle P A M B α β h)
include o

theorem large_fan : (Rows.fan A M B).card=5*h := by
  obtain ⟨ha,hb,ham,hmb,hab⟩ := o.dense
  rw [o.fan_card,dense_orbit o.unA o.pos o.orbitA o.left ha,
    dense_orbit o.unB o.pos o.orbitB o.right hb,
    o.orbitA.full_card o.orbitM o.unA o.unM o.pos o.left o.nonempty ham,
    o.orbitA.full_card o.orbitB o.unA o.unB o.pos o.left o.right hab,
    o.orbitB.full_card o.orbitM o.unB o.unM o.pos o.right o.nonempty (by omega)]
  omega

theorem powers_le : (powers P h).card≤3 := by
  rw [o.join,powers_union,powers_union]
  have := card_union_le (powers A h) (powers M h)
  have := card_union_le (powers A h∪powers M h) (powers B h)
  have := orbit_powers o.orbitA
  have := orbit_powers o.orbitB
  have := orbit_powers o.orbitM
  omega

theorem separate (hn : ¬∃ a∈A, ∃ x∈M, ∃ b∈B, (x*x)^h=(a*b)^h) :
    Disjoint (Rows.fan A M B) (products M) := by
  refine disjoint_left.mpr ?_
  intro p hp hm
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products o.unM).mp hm
  have he : φ x=φ y := (phase_eq (o.unM _ hx) (o.unM _ hy)).mpr ⟨h,o.pos,o.orbitM _ hx _ hy⟩
  have hφ := phase_mul (o.unM _ hx) (o.unM _ hy)
  have h₁ := o.mid _ hx
  simp only [Rows.fan,mem_union] at hp
  rcases hp with (((hp|hp)|hp)|hp)|hp
  · linarith [o.first hp]
  · obtain ⟨a,ha,z,hz,hp⟩ := mem_mul.mp hp
    have hu : φ x=φ z := (phase_eq (o.unM _ hx) (o.unM _ hz)).mpr
      ⟨h,o.pos,o.orbitM _ hx _ hz⟩
    have hv := phase_mul (o.unA _ ha) (o.unM _ hz)
    rw [hp,o.low _ ha] at hv
    linarith
  · obtain ⟨a,ha,b,hb,hp⟩ := mem_mul.mp hp
    exact hn ⟨a,ha,x,hx,b,hb,by rw [hp,mul_pow,mul_pow,o.orbitM _ hx _ hy]⟩
  · obtain ⟨a,ha,z,hz,hp⟩ := mem_mul.mp hp
    have hu : φ x=φ z := (phase_eq (o.unM _ hx) (o.unM _ hz)).mpr
      ⟨h,o.pos,o.orbitM _ hx _ hz⟩
    have hv := phase_mul (o.unB _ ha) (o.unM _ hz)
    rw [hp,o.high _ ha] at hv
    linarith
  linarith [o.fifth hp]

theorem triple (hn : ¬∃ a∈A, ∃ x∈M, ∃ b∈B, (x*x)^h=(a*b)^h) : Triple P h := by
  have hl : Rows.fan A M B∪products M⊆products P :=
    union_subset o.fan_sub (image_mono _ (codes_mono o.subM))
  have hc := card_le_card hl
  rw [card_union_of_disjoint (o.separate hn),o.large_fan,prod_card P] at hc
  have := o.count
  have := o.size
  have := o.orbitA.card o.pos o.unA
  have := o.orbitB.card o.pos o.unB
  have := o.orbitM.card o.pos o.unM
  have := o.card
  have := o.sum_bound
  have := products_lower o.unM (by omega)
  exact triple_of o.unit (by omega) o.powers_le (by omega) (by omega)

end Middle

end Directions.BandGap.Lift.Drop.Gram.Window
