/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticRadialEnds

/-!
# The centre of an ellipse forces a linear gap whenever the rim has two phases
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



def inverse (P : Finset ℂ) := P.image (·⁻¹)

theorem inverse_unit (hu : UnitSet P) : UnitSet (inverse P) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [norm_inv,hu _ hy,inv_one]

theorem inverse_anti (ha : AntipodeFree P) : AntipodeFree (inverse P) := by
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  rw [←inv_neg] at he
  exact ha _ hu (inv_injective he ▸ hv)

theorem inverse_size (P : Finset ℂ) : (inverse P).card=P.card :=
  card_image_of_injective _ inv_injective

theorem inverse_halo (hu : UnitSet P) : (halo (inverse P)).card ≤ (halo P).card := by
  rw [←inverse_size (halo P)]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨a,ha,b,hb,hne,rfl⟩ := (mem_products (inverse_unit hu)).mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_union_left _ (included hu hx hy (ne_of_apply_ne _ hne)),
      mul_inv ..⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ hx),by simp⟩

theorem inverse_phase (hu : ‖x‖=1) : φ (x⁻¹)= -φ x := by
  rw [←one_div,phase_div norm_one hu,phase_one,zero_sub]

theorem inverse_rows (o : Rows P A M B α β) :
    Rows (inverse P) (inverse B) (inverse M) (inverse A) (-β) (-α) := by
  refine ⟨inverse_unit o.unit,neg_lt_neg o.less,o.right.image _,o.left.image _,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    rw [inverse_phase (o.unB _ hx'),o.high _ hx']
  · intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    rw [inverse_phase (o.unM _ hx')]
    exact ⟨neg_lt_neg (o.mid _ hx').2,neg_lt_neg (o.mid _ hx').1⟩
  · intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    rw [inverse_phase (o.unA _ hx'),o.low _ hx']
  rw [o.join]
  simp only [inverse,image_union]
  ac_rfl

/-- A rim meeting two distinct classes modulo rational angles forces
strictly more than 17n/8 - 13/4 directions after adjoining its centre. -/
theorem radial_gap (hu : UnitSet P) (ha : AntipodeFree P) (hn : 2≤Corona.classes P) :
    17*P.card < 8*(codes (insert 0 P)).card+26 := by
  obtain ⟨A,M,B,α,β,o⟩ := rows_multi hu hn
  have := last_bound o ha
  have h := last_bound (inverse_rows o) (inverse_anti ha)
  rw [inverse_size,inverse_size] at h
  have := ends_cost o ha
  have := inverse_halo hu
  rw [←halo_count hu]
  omega

theorem radial_single (hu : UnitSet P) (ha : AntipodeFree P)
    (hn : 42≤P.card) (hm : (codes (insert 0 P)).card≤2*(P.card+1)) :
    Corona.classes P≤1 := by
  by_contra! h
  have := radial_gap hu ha h
  omega

end Directions.BandGap.Lift.Drop.Gram.Window
