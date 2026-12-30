/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdBound
/-!
# Two extremal rows in the restricted product set
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


theorem card_left (hx : x∈X) (hn : x≠0) (Y : Finset ℂ) : Y.card≤(X*Y).card := by
  have hs : Y.image (x*·)⊆X*Y := image_subset_iff.mpr fun _ hy => mul_mem_mul hx hy
  have he := card_le_card hs
  rwa [card_image_of_injective _ (show Function.Injective (x*·) from fun _ _ => mul_left_cancel₀ hn)] at he

theorem translate (hx : x∈X) (hn : x≠0) (he : (X*Y).card=Y.card) :
    X*Y=Y.image (x*·) :=
  (eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hy => mul_mem_mul hx hy)
    (by rw [card_image_of_injective _ (show Function.Injective (x*·) from fun _ _ => mul_left_cancel₀ hn),he])).symm

structure Rows (P A M B : Finset ℂ) (α β : ℝ) : Prop where
  unit : UnitSet P
  less : α<β
  left : A.Nonempty
  right : B.Nonempty
  low : ∀ x∈A, φ x=α
  mid : ∀ x∈M, α<φ x ∧ φ x<β
  high : ∀ x∈B, φ x=β
  join : P=A∪M∪B

namespace Rows
variable (o : Rows P A M B α β)
include o

theorem subA : A⊆P := by rw [o.join];exact fun _ h => mem_union_left _ (mem_union_left _ h)
theorem subM : M⊆P := by rw [o.join];exact fun _ h => mem_union_left _ (mem_union_right _ h)
theorem subB : B⊆P := by rw [o.join];exact fun _ h => mem_union_right _ h
theorem unA : UnitSet A := fun _ hx => o.unit _ (o.subA hx)
theorem unB : UnitSet B := fun _ hx => o.unit _ (o.subB hx)
theorem unM : UnitSet M := fun _ hx => o.unit _ (o.subM hx)
theorem card : P.card=A.card+M.card+B.card := by
  rw [o.join,card_union_of_disjoint,card_union_of_disjoint]
  · exact disjoint_left.mpr fun x ha hm => (o.mid x hm).1.ne (o.low x ha).symm
  rw [disjoint_union_left]
  exact ⟨disjoint_left.mpr fun x ha hb => o.less.ne ((o.low x ha).symm.trans (o.high x hb)),
    disjoint_left.mpr fun x hm hb => (o.mid x hm).2.ne (o.high x hb)⟩

theorem left_le : M.card≤(A*M).card := by
  obtain ⟨x,hx⟩ := o.left
  exact card_left hx (unit_ne (o.unA _ hx)) M

theorem right_le : M.card≤(B*M).card := by
  obtain ⟨x,hx⟩ := o.right
  exact card_left hx (unit_ne (o.unB _ hx)) M

theorem cross_le : A.card≤(A*B).card ∧ B.card≤(A*B).card := by
  obtain ⟨x,hx⟩ := o.left
  obtain ⟨y,hy⟩ := o.right
  exact ⟨by rw [mul_comm];exact card_left hy (unit_ne (o.unB _ hy)) A,
    card_left hx (unit_ne (o.unA _ hx)) B⟩

theorem first (hx : x∈products A) : φ x=α+α := by
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_products o.unA).mp hx
  rw [phase_mul (o.unA _ ha) (o.unA _ hb),o.low _ ha,o.low _ hb]

theorem second (hx : x∈A*M) : α+α<φ x ∧ φ x<α+β := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  rw [phase_mul (o.unA _ ha) (o.unM _ hb),o.low _ ha]
  simpa using o.mid _ hb

theorem third (hx : x∈A*B) : φ x=α+β := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  rw [phase_mul (o.unA _ ha) (o.unB _ hb),o.low _ ha,o.high _ hb]

theorem fourth (hx : x∈B*M) : α+β<φ x ∧ φ x<β+β := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  rw [phase_mul (o.unB _ ha) (o.unM _ hb),o.high _ ha,add_comm α β]
  simpa using o.mid _ hb

theorem fifth (hx : x∈products B) : φ x=β+β := by
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_products o.unB).mp hx
  rw [phase_mul (o.unB _ ha) (o.unB _ hb),o.high _ ha,o.high _ hb]

def fan (A M B : Finset ℂ) := products A ∪ A*M ∪ A*B ∪ B*M ∪ products B

theorem fan_card :
    (fan A M B).card=(products A).card+(A*M).card+(A*B).card+(B*M).card+(products B).card := by
  unfold fan
  rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint]
  all_goals
    try simp only [disjoint_union_left]
    simp only [disjoint_left]
    repeat' apply And.intro
    all_goals
      intro x hx hy
      have h₁ := o.less
      first | have h₂ := o.first hx | have h₂ := o.second hx |
        have h₂ := o.third hx | have h₂ := o.fourth hx
      first | have h₃ := o.second hy | have h₃ := o.third hy |
        have h₃ := o.fourth hy | have h₃ := o.fifth hy
      linarith

theorem fan_sub : fan A M B⊆products P := by
  intro z hz
  simp only [fan,mem_union] at hz
  rcases hz with (((ha₀|hl)|hc)|hr)|hb₀
  · obtain ⟨a,ha,b,hb,hd,rfl⟩ := (mem_products o.unA).mp ha₀
    exact included o.unit (o.subA ha) (o.subA hb) hd
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hl
    exact included o.unit (o.subA ha) (o.subM hb) fun he =>
      (o.mid b hb).1.ne ((o.low _ ha).symm.trans (congrArg φ he))
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hc
    exact included o.unit (o.subA ha) (o.subB hb) fun he =>
      o.less.ne ((o.low _ ha).symm.trans ((congrArg φ he).trans (o.high _ hb)))
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hr
    exact included o.unit (o.subB ha) (o.subM hb) fun he =>
      (o.mid b hb).2.ne ((congrArg φ he.symm).trans (o.high _ ha))
  obtain ⟨a,ha,b,hb,hd,rfl⟩ := (mem_products o.unB).mp hb₀
  exact included o.unit (o.subB ha) (o.subB hb) hd

end Rows

theorem of_thin (o : Thin P h) (hn : 25≤P.card) :
    ∃ A M B α β, Rows P A M B α β ∧ 13≤M.card := by
  have he := card_pos.mp (show 0<P.card by omega)
  obtain ⟨a,ha,hl⟩ := P.exists_min_image φ he
  obtain ⟨b,hb,hr⟩ := P.exists_max_image φ he
  have hd : φ a<φ b := by
    by_contra! ht
    have hs : P⊆cell P (φ a) := fun x hx =>
      mem_cell.mpr ⟨hx,le_antisymm ((hr x hx).trans ht) (hl x hx)⟩
    have := (card_le_card hs).trans (o.bound _)
    omega
  let M := P.filter (fun x => φ a<φ x ∧ φ x<φ b)
  have ho : Rows P (cell P (φ a)) M (cell P (φ b)) (φ a) (φ b) := by
    refine ⟨o.unit,hd,⟨a,mem_cell.mpr ⟨ha,rfl⟩⟩,⟨b,mem_cell.mpr ⟨hb,rfl⟩⟩,
      fun _ hx => (mem_cell.mp hx).2,fun _ hx => (mem_filter.mp hx).2,
      fun _ hx => (mem_cell.mp hx).2,?_⟩
    ext x
    simp only [M,mem_cell,mem_union,mem_filter]
    constructor
    · intro hx
      rcases (hl x hx).eq_or_lt with h|h
      · exact .inl (.inl ⟨hx,h.symm⟩)
      rcases (hr x hx).eq_or_lt with e|e
      · exact .inr ⟨hx,e⟩
      exact .inl (.inr ⟨hx,h,e⟩)
    rintro ((h|h)|h) <;> exact h.1
  exact ⟨_,_,_,_,_,ho,by have := ho.card;have := o.bound (φ a);have := o.bound (φ b);omega⟩

end Directions.BandGap.Lift.Drop.Gram.Three
