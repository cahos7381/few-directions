/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowPool

/-!
# The smallest positive phase generates every layer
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


structure Stride (P : Finset ℂ) (g w : ℂ) : Prop extends Short P g where
  member : w∈pool P
  projects : proj g w∈band P g
  positive : 0<φ w
  le : φ w≤φ g
  least : ∀ x∈pool P, proj g x∈band P g → 0<φ x → φ w≤φ x

theorem Short.stride (o : Short P g) : ∃ w, Stride P g w := by
  let S := (pool P).filter (fun x => proj g x∈band P g ∧ 0<φ x)
  have hg : g∈S := mem_filter.mpr ⟨in_pool o.toArc o.last,o.in_band o.last,o.pos⟩
  obtain ⟨w,hw,he⟩ := S.exists_min_image φ ⟨g,hg⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hw
  exact ⟨w,o,h₁,h₂,h₃,he _ hg,fun _ hx hc hp => he _ (mem_filter.mpr ⟨hx,hc,hp⟩)⟩

namespace Stride
variable (o : Stride P g w)
include o

theorem unit_w : ‖w‖=1 := pool_unit o.unit _ o.member

theorem pow (i : ℕ) : proj g (w^i)∈band P g := by
  induction i with
  | zero => rw [pow_zero];exact o.in_band o.first
  | succ i ih =>
    rw [pow_succ,proj_mul (pow_ne_zero _ (unit_ne o.unit_w)) (unit_ne o.unit_w)]
    exact o.short.mul ih o.projects

theorem locate (hx : x∈P) :
    ∃ i : ℕ, φ x=i*φ w ∧ x∈Directions.layer (kernel P g).card (w^i) := by
  let i := ⌊φ x/φ w⌋₊
  have hi : (i:ℝ) * φ w ≤ φ x :=
    (le_div_iff₀ o.positive).mp (Nat.floor_le (div_nonneg (o.bounds _ hx).1 o.positive.le))
  have hj : φ x < ((i:ℝ)+1) * φ w :=
    (div_lt_iff₀ o.positive).mp (Nat.lt_floor_add_one _)
  have hu : ‖w^i‖=1 := by rw [norm_pow,o.unit_w,one_pow]
  have hv := unit_ne hu
  have hy : ‖x/w^i‖=1 := by rw [norm_div,o.unit _ hx,hu,div_one]
  have hc : proj g (x/w^i)∈band P g := by
    rw [proj_div (unit_ne (o.unit _ hx)) hv,div_eq_mul_inv (proj g x)]
    exact o.short.mul (o.in_band hx) (Small.inv (o.pow i))
  have hs : φ (x/w^i)=φ x-i*φ w := by rw [phase_div (o.unit _ hx) hu,phase_pow o.unit_w]
  have hlt : φ (x/w^i)<φ w := by linarith
  have he : φ (x/w^i)=0 := by
    rcases (show 0≤φ (x/w^i) by linarith).eq_or_lt with he|he
    · exact he.symm
    exact (hlt.not_ge (o.least _ (o.rep hy hc he.le (hlt.trans_le o.le)) hc he)).elim
  refine ⟨i,by linarith,?_⟩
  have hk := o.kernel_mem hy hc he
  rw [o.kernel_eq] at hk
  exact mem_image.mpr ⟨_,hk,mul_div_cancel₀ _ hv⟩

theorem layers (hk : φ g=k*φ w) : P⊆stack 1 w (kernel P g).card (k+1) := by
  intro x hx
  obtain ⟨i,hi,hl⟩ := o.locate hx
  have hil : (i:ℝ)*φ w≤k*φ w := hi.symm.trans_le ((o.bounds _ hx).2.trans_eq hk)
  have h : i≤k := by exact_mod_cast (mul_le_mul_iff_left₀ o.positive).mp hil
  exact mem_stack.mpr ⟨i,by omega,by rwa [one_mul]⟩

theorem frame (hk : φ g=k*φ w) : Corona.Frame 1 w (kernel P g).card (k+1) := by
  have hk' : 0<k := by
    by_contra! h
    have := o.pos
    rw [show k=0 by omega,Nat.cast_zero,zero_mul] at hk
    linarith
  exact ⟨norm_one,o.unit_w,(aperiodic_iff o.unit_w).mpr o.positive.ne',o.kernel_pos,by omega⟩

theorem compatible (hs : System K u P) : Compatible K (kernel P g).card w :=
  ⟨u,hs.nonzero,hs.square,pool_axes hs o.member,fun _ hx => pool_axes hs (o.root hx).1⟩

end Stride

end Directions.BandGap.Lift.Drop.Gram.Window
