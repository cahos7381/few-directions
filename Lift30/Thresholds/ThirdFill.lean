/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdWalk
/-!
# Full interior polygons and the two incomplete endpoints
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b v : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


/-- A stack with at least two full interior layers. The two ends are arbitrary nonempty subsets. -/
structure Border (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop where
  frame : Corona.Frame a g h (k+2)
  length : 2≤k
  sub : P⊆stack a g h (k+2)
  first : (tip P a h).Nonempty
  last : (tip P (a*g^(k+1)) h).Nonempty
  full : ∀ i : ℕ, 0 < i → i < k+1 → Directions.layer h (a*g^i)⊆P

namespace Walk
variable (o : Walk P A M B α β a b x y)
include o

theorem length : 2≤Corona.classes M := by
  by_contra! he
  exact o.gap.ne (card_le_one_iff.mp (show (M.image φ).card≤1 from Nat.le_of_lt_succ he)
    (mem_image_of_mem _ o.hx) (mem_image_of_mem _ o.hy))

theorem position (hi : i<Corona.classes M) : (cell M (φ y+i*φ (a/x))).Nonempty := by
  rw [cell_nonempty,o.scale]
  exact mem_image.mpr ⟨i,mem_range.mpr hi,by ring⟩

theorem index (hz : z∈M) : ∃ i<Corona.classes M, φ z=φ y+i*φ (a/x) := by
  have hi := mem_image_of_mem φ hz
  rw [o.scale] at hi
  obtain ⟨i,hi,rfl'⟩ := mem_image.mp hi
  exact ⟨i,mem_range.mp hi,rfl'.symm.trans (by ring)⟩

theorem endpoint : φ x=φ y+(Corona.classes M-1:ℕ)*φ (a/x) := by
  have hk := o.length
  obtain ⟨z,hz⟩ := o.position (i:=Corona.classes M-1) (by omega)
  obtain ⟨hz,e⟩ := mem_cell.mp hz
  have hi := o.min _ hz
  rw [e] at hi
  apply le_antisymm hi
  obtain ⟨j,hj,he⟩ := o.index o.hx
  exact he ▸ add_le_add_right (mul_le_mul_of_nonpos_right
    (by exact_mod_cast (show j≤Corona.classes M-1 by omega)) o.step_neg.le) _

theorem same_power (hc : c∈A*B) (hd : v∈A*B) : c^(A*B).card=v^(A*B).card :=
  o.cross_power o.hx o.hy o.gap o.min o.max hc hd

theorem cell_power (i : ℕ) (hz : z∈M) (he : φ z=φ y+i*φ (a/x)) :
    z^(A*B).card=(y*(a/x)^i)^(A*B).card := by
  induction i generalizing z with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at he
    have hv := o.central o.hx hz (by rw [he];exact o.gap) o.min
      (by rw [he];exact o.max)
    have hh := o.same_power hv (o.central o.hx o.hy o.gap o.min o.max)
    rw [mul_pow,mul_pow] at hh
    rw [pow_zero,mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ (unit_ne o.unX)) hh
  | succ i ih =>
    have hg := unit_ne o.step
    have ht := o.advance hz (by
      rw [he]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) o.step_neg))
    have hh := ih ht (by
      rw [phase_div (o.unM _ hz) o.step,he]
      push_cast
      ring)
    rw [div_pow,div_eq_iff (pow_ne_zero _ hg)] at hh
    rw [pow_succ,←mul_assoc,mul_pow (y*(a/x)^i)]
    exact hh

theorem cell_eq (hi : i<Corona.classes M) :
    cell M (φ y+i*φ (a/x)) = Directions.layer (A*B).card (b*(a/x)^(i+1)) := by
  have h₁ := unit_ne o.unY
  have h₂ := unit_ne o.step
  have ht : b*(a/x)^(i+1)=y*(a/x)^i := by rw [pow_succ',←mul_assoc,←o.top]
  have hn := mul_ne_zero h₁ (pow_ne_zero i h₂)
  rw [ht]
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨hz,he⟩ := mem_cell.mp hz
    exact (mem_layer o.cross_pos hn).mpr (o.cell_power i hz he)
  obtain ⟨z,hz⟩ := o.position hi
  rw [card_layer o.cross_pos hn]
  exact o.cell_lower hz

theorem last_power : a^(A*B).card=(b*(a/x)^(Corona.classes M+1))^(A*B).card := by
  have hk := o.length
  have hi := o.cell_power (Corona.classes M-1) o.hx o.endpoint
  calc
    _ = (x*(a/x))^(A*B).card := by rw [mul_div_cancel₀ _ (unit_ne o.unX)]
    _ = (y*(a/x)^(Corona.classes M-1)*(a/x))^(A*B).card := by
      rw [mul_pow x,hi,←mul_pow]
    _ = _ := by rw [o.top,mul_assoc b,←pow_succ',Nat.sub_add_cancel (by omega),mul_assoc,←pow_succ]

theorem frame : Corona.Frame b (a/x) (A*B).card (Corona.classes M+2) :=
  ⟨o.unR,o.step,(aperiodic_iff o.step).mpr o.step_neg.ne,o.cross_pos,by omega⟩

theorem first_sub : B⊆Directions.layer (A*B).card b := by
  intro z hz
  have he := o.same_power (mul_mem_mul o.ha hz) (mul_mem_mul o.ha o.hb)
  rw [mul_pow,mul_pow] at he
  exact (mem_layer o.cross_pos (unit_ne o.unR)).mpr
    (mul_left_cancel₀ (pow_ne_zero _ (unit_ne o.unL)) he)

theorem last_sub : A⊆Directions.layer (A*B).card (b*(a/x)^(Corona.classes M+1)) := by
  intro z hz
  have he := o.same_power (mul_mem_mul hz o.hb) (mul_mem_mul o.ha o.hb)
  rw [mul_pow,mul_pow] at he
  exact (mem_layer o.cross_pos (unit_ne (o.frame.coord_unit _))).mpr
    ((mul_right_cancel₀ (pow_ne_zero _ (unit_ne o.unR)) he).trans o.last_power)

theorem border : Border P b (a/x) (A*B).card (Corona.classes M) := by
  refine ⟨o.frame,o.length,?_,⟨b,mem_inter.mpr ⟨o.subB o.hb,o.first_sub o.hb⟩⟩,
    ⟨a,mem_inter.mpr ⟨o.subA o.ha,o.last_sub o.ha⟩⟩,?_⟩
  · intro z hz
    rw [o.join] at hz
    apply mem_stack.mpr
    rcases mem_union.mp hz with hz|hz
    · rcases mem_union.mp hz with hz|hz
      · exact ⟨_,by omega,o.last_sub hz⟩
      obtain ⟨i,hi,he⟩ := o.index hz
      exact ⟨i+1,by omega,(o.cell_eq hi) ▸ (mem_cell.mpr ⟨hz,he⟩)⟩
    exact ⟨0,by omega,by simpa using o.first_sub hz⟩
  rintro (_|i) hi hj z hz
  · omega
  rw [←o.cell_eq (by omega : i<Corona.classes M)] at hz
  exact o.subM (mem_cell.mp hz).1

end Walk

theorem cover (t : Thin P h) (hn : 25≤P.card) (ho : Odd P.card)
    (he : (codes P).card+3=2*P.card) : ∃ a g l k, Border P a g l k := by
  obtain ⟨A,M,B,α,β,o,hm⟩ := of_thin t hn
  obtain ⟨a,b,x,y,w⟩ := (o.tight t ho (by rwa [prod_card])).walk t hm
  exact ⟨_,_,_,_,w.border⟩

end Directions.BandGap.Lift.Drop.Gram.Three
