/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowMask

/-!
# A disjoint family of representations for every central label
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


variable {M₀ M₁ : Mask} {p v b₀ : Address} {e L₀ : ℕ}

def low (k e : ℕ) (p : Address) : Address := ((e-k)+p.1,p.2)
def high (k e : ℕ) (z : ℂ) (p : Address) : Address := (e-((e-k)+p.1),z/p.2)

theorem match_order (hp : p.1<r) (hl : 2*r≤e+1) (hr : e+2*r≤2*k+1) :
    (low k e p).1 < (high k e z p).1 ∧ (high k e z p).1 ≤ k ∧
      (low k e p).1+(high k e z p).1=e := by
  simp only [low,high]
  omega

theorem match_pair (hh : 0<h) (hz : z∈Directions.roots h)
    (hl : 2*r≤e+1) (hr : e+2*r≤2*k+1) (hp : p∈range r ×ˢ Directions.roots h) :
    low k e p∈board h k ∧ high k e z p∈board h k ∧
    low k e p≠high k e z p ∧ combine (low k e p) (high k e z p)=(e,z) := by
  obtain ⟨hi,hw⟩ := mem_product.mp hp
  obtain ⟨hlt,hb,he⟩ := match_order (z:=z) (mem_range.mp hi) hl hr
  refine ⟨board_mem.mpr ⟨hlt.le.trans hb,hw⟩,
    board_mem.mpr ⟨hb,ratio_root hh hz hw⟩,
    fun h' => hlt.ne (congrArg Prod.fst h'),Prod.ext he ?_⟩
  change p.2*(z/p.2)=z
  rw [mul_div_cancel₀ _ (root_nz hh hw)]

theorem high_inj (hz : z≠0) (hp : p.1<r) (hv : v.1<r)
    (hl : 2*r≤e+1) (hr : e+2*r≤2*k+1)
    (he : high k e z p=high k e z v) : p=v := by
  simp only [high,Prod.mk.injEq] at he
  rw [div_eq_mul_inv,div_eq_mul_inv] at he
  exact Prod.ext (by omega) (inv_injective (mul_left_cancel₀ hz he.2))

theorem opposite_sides (hp : p.1<r) (hv : v.1<r)
    (hl : 2*r≤e+1) (hr : e+2*r≤2*k+1) :
    low k e p≠high k e z v := by
  intro he
  simp only [low,high,Prod.mk.injEq] at he
  omega

theorem match_full (hh : 0<h) (hz : z∈Directions.roots h)
    (hl : 2*r≤e+1) (hr : e+2*r≤2*k+1)
    (hd : (board h k \ M₀).card < r*h) : (e,z)∈labelsOf M₀ := by
  let T := range r ×ˢ Directions.roots h
  let miss : Address → Address := fun p => if low k e p∈M₀ then high k e z p else low k e p
  by_contra hm
  have hf : ∀ p∈T, miss p∈board h k \ M₀ := by
    intro p hp
    obtain ⟨hx,hy,hn,he⟩ := match_pair hh hz hl hr hp
    unfold miss
    split
    · rename_i h'
      exact mem_sdiff.mpr ⟨hy,fun hv => hm (labels_mem.mpr ⟨_,h',_,hv,hn,he⟩)⟩
    exact mem_sdiff.mpr ⟨hx,by assumption⟩
  have hi : Set.InjOn miss T := by
    intro p hp v hv he
    have hp' := mem_range.mp (mem_product.mp hp).1
    have hv' := mem_range.mp (mem_product.mp hv).1
    unfold miss at he
    split at he <;> split at he
    · exact high_inj (root_nz hh hz) hp' hv' hl hr he
    · exact (opposite_sides hv' hp' hl hr he.symm).elim
    · exact (opposite_sides hp' hv' hl hr he).elim
    simp only [low,Prod.mk.injEq] at he
    exact Prod.ext (by omega) he.2
  have hc := card_le_card_of_injOn miss (fun _ hp => hf _ hp) hi
  rw [show T.card=r*h by rw [show T=range r ×ˢ Directions.roots h from rfl,
    card_product,card_range,card_roots hh]] at hc
  omega

end Directions.BandGap.Lift.Drop.Gram.Window
