/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdDense
/-!
# Excluding positive slack in the two rows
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


/-- Small angular fibres. -/
structure Score (n m : ℕ) : Prop where
  pos : 0<n
  small : n≤6
  two : n=2 → m=1
  three : n=3 → 3≤m
  four : n=4 → 4≤m
  many : 5≤n → m=6

theorem score (t : Thin P h) (hs : A⊆P) (hn : A.Nonempty)
    (he : ∀ x∈A, φ x=α) : Score A.card (products A).card := by
  obtain ⟨x,hx⟩ := hn
  have hv : A⊆cell P (φ x) := fun y hy => mem_cell.mpr ⟨hs hy,(he _ hy).trans (he _ hx).symm⟩
  have hs' := hv.trans (t.at_point (hs hx))
  have hu : UnitSet A := fun _ hy => t.unit _ (hs hy)
  have hi := stats (hu _ hx) t.pos hs'
  have ht := t.small
  have hb := hi.bound
  refine ⟨card_pos.mpr ⟨x,hx⟩,hb.trans ht,hi.two,fun h => hi.three h.ge,?_,?_⟩
  · intro h
    by_contra! h'
    have := four_of_symmetric hu h (symmetric_of_four hu h h'.le)
    omega
  intro h₀
  have := t.parity
  rw [Nat.even_iff] at this
  rw [hi.dense (by omega)]
  omega

theorem Score.limit (o : Score n m) : 2*n≤m+n+1 ∧ (n≠2 → 2*n≤m+n ∨ n=1) := by
  rcases o with ⟨_,_,_,_,_,_⟩
  omega

theorem Score.big (o : Score n m) (hp : 4≤n) (he : m≤n) :
    (n=4 ∧ m=4) ∨ n=6 := by
  rcases o with ⟨_,_,_,_,_,_⟩
  omega

theorem limits {a b c p q : ℕ}
    (ha : Score a p) (hb : Score b q) (h₁ : a≤c) (h₂ : b≤c)
    (he : c+p+q+4≤2*a+2*b) :
    (a=2 ∧ b=2 ∧ c=2 ∧ p=1 ∧ q=1) ∨
    (4≤a ∧ 4≤b ∧ ((a=4 ∧ p=4) ∨ a=6) ∧ ((b=4 ∧ q=4) ∨ b=6) ∧
      2*a+2*b≤p+q+c+4) ∨
    (5≤a ∧ 5≤b ∧ 2*a+2*b+9≤p+q+c+3+a+b) := by
  have h₃ := ha.limit
  have h₄ := hb.limit
  by_cases hm : 4≤a ∧ 4≤b
  · by_cases ht : 5≤a ∧ 5≤b
    · right;right
      have := ha.many ht.1
      have := hb.many ht.2
      have := ha.small
      have := hb.small
      omega
    have hp : a≤p := by have := ha.four;have := ha.many;have := ha.small;omega
    have hq : b≤q := by have := hb.four;have := hb.many;have := hb.small;omega
    exact .inr (.inl ⟨hm.1,hm.2,ha.big hm.1 (by omega),hb.big hm.2 (by omega),by omega⟩)
  left
  have := ha.two
  have := hb.two
  have := ha.three
  have := hb.three
  omega

theorem small_symmetric (hu : UnitSet A) (hv : UnitSet B)
    (ha : A.card=2) (hb : B.card=2) (hc : (A*B).card=2) : Symmetric A := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp ha
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hb
  have h₁ : x≠0 := unit_ne (hu x (by simp))
  have h₂ : y≠0 := unit_ne (hu y (by simp))
  have h₃ : a≠0 := unit_ne (hv a (by simp))
  have h₄ : b≠0 := unit_ne (hv b (by simp))
  have ht := translate (X:={x,y}) (Y:={a,b}) (x:=x) (by simp) h₁ (by simp [hc,hab])
  have h₅ : y*a=x*b := by
    have h : y*a∈({x,y} : Finset ℂ)*{a,b} := mul_mem_mul (by simp) (by simp)
    rw [ht] at h
    simp only [image_insert,image_singleton,mem_insert,mem_singleton] at h
    exact h.resolve_left (fun he => hxy (mul_right_cancel₀ h₃ he.symm))
  have h₆ : y*b=x*a := by
    have h : y*b∈({x,y} : Finset ℂ)*{a,b} := mul_mem_mul (by simp) (by simp)
    rw [ht] at h
    simp only [image_insert,image_singleton,mem_insert,mem_singleton] at h
    exact h.resolve_right (fun he => hxy (mul_right_cancel₀ h₄ he.symm))
  have hh : y^2=x^2 := mul_right_cancel₀ (mul_ne_zero h₃ h₄) (calc
    y^2*(a*b) = y*a*(y*b) := by ring
    _ = x*b*(x*a) := by rw [h₅,h₆]
    _ = x^2*(a*b) := by ring)
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left hxy.symm
  rw [he]
  intro z hz
  simp only [mem_insert,mem_singleton] at hz ⊢
  rcases hz with rfl|rfl <;> simp

theorem large_symmetric (t : Thin P h) (hs : A⊆P) (he : ∀ x∈A, φ x=α)
    (hm : (A.card=4 ∧ (products A).card=4) ∨ A.card=6) : Symmetric A := by
  rcases hm with ⟨ha,hp⟩|ha
  · exact symmetric_of_four (fun _ hx => t.unit _ (hs hx)) ha hp.le
  intro x hx
  have hi : cell A (φ x)=A := Subset.antisymm (fun _ h => (mem_cell.mp h).1)
    (fun _ h => mem_cell.mpr ⟨h,(he _ h).trans (he _ hx).symm⟩)
  exact (t.of_subset hs).uniform hx (by rw [hi,ha])

theorem Rows.slack (o : Rows P A M B α β) (t : Thin P h)
    (ho : Odd P.card) (he : (products P).card+3=2*P.card) :
    (products A).card+(products B).card+(A*B).card+3=2*A.card+2*B.card := by
  have hl := o.left_le
  have hr := o.right_le
  have hc := o.card
  have hd := card_le_card o.fan_sub
  rw [o.fan_card] at hd
  have hall : Symmetric A → Symmetric B → 2*A.card+2*B.card≤
      (products A).card+(products B).card+(A*B).card+4 → False := by
    intro ha hb hn
    have := paired_even o.unA ha
    have := paired_even o.unB hb
    have := paired_even (unit_product o.unA o.unM) (paired_product ha)
    have := paired_even (unit_product o.unB o.unM) (paired_product hb)
    rw [Nat.odd_iff] at ho
    simp only [Nat.even_iff] at *
    omega
  by_contra hn
  obtain ⟨h₁,h₂⟩ := o.cross_le
  rcases limits (score t o.subA o.left o.low) (score t o.subB o.right o.high)
    h₁ h₂ (by omega) with ⟨ha,hb,hm,_,_⟩|⟨_,_,ha,hb,hm⟩|⟨ha,hb,hm⟩
  · exact hall (small_symmetric o.unA o.unB ha hb hm)
      (small_symmetric o.unB o.unA hb ha (by rwa [mul_comm])) (by omega)
  · exact hall (large_symmetric t o.subA o.low ha) (large_symmetric t o.subB o.high hb) hm
  have hi := o.dense_even t ha hb (by omega)
  rw [Nat.even_iff] at hi
  omega

structure Tight (P A M B : Finset ℂ) (α β : ℝ) : Prop extends Rows P A M B α β where
  exactRows : products P=Rows.fan A M B
  fixedA : (A*M).card=M.card
  fixedB : (B*M).card=M.card

theorem Rows.tight (o : Rows P A M B α β) (t : Thin P h)
    (ho : Odd P.card) (he : (products P).card+3=2*P.card) :
    Tight P A M B α β := by
  have h₁ := o.left_le
  have h₂ := o.right_le
  have h₃ := o.card
  have h₄ := card_le_card o.fan_sub
  have h₅ := o.fan_card
  have h₆ := o.slack t ho he
  exact ⟨o,(eq_of_subset_of_card_le o.fan_sub (by omega)).symm,by omega,by omega⟩

end Directions.BandGap.Lift.Drop.Gram.Three
