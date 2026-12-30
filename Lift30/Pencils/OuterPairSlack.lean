/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterDoubled
/-!
# An apparent one-direction excess folds to an exact fan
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
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


namespace Rows
variable (o : Rows P A M B α β)
include o

theorem folded_member (ha : (doubled A).card=1) (hb : (doubled B).card=1)
    (hx : x∈P) (hy : y∈P) (hne : x^2≠y^2) (hp : x*y∈fan A M B) :
    (x*y)^2∈fan (doubled A) (doubled M) (doubled B) := by
  have hφ := phase_mul (o.unit _ hx) (o.unit _ hy)
  simp only [fan,mem_union] at hp ⊢
  rcases hp with ((((h|h)|h)|h)|h)
  · have hx' := o.first_only hx
    have hy' := o.first_only hy
    exact (hne (card_le_one_iff.mp ha.le (mem_image_of_mem _ (hx'.2 (by linarith [o.first h,hx'.1,hy'.1])))
      (mem_image_of_mem _ (hy'.2 (by linarith [o.first h,hx'.1,hy'.1]))))).elim
  · exact .inl (.inl (.inl (.inr (doubled_mul h))))
  · exact .inl (.inl (.inr (doubled_mul h)))
  · exact .inl (.inr (doubled_mul h))
  have hx' := o.last_only hx
  have hy' := o.last_only hy
  exact (hne (card_le_one_iff.mp hb.le (mem_image_of_mem _ (hx'.2 (by linarith [o.fifth h,hx'.1,hy'.1])))
    (mem_image_of_mem _ (hy'.2 (by linarith [o.fifth h,hx'.1,hy'.1]))))).elim

theorem folded_tight (ha : (doubled A).card=1) (hb : (doubled B).card=1)
    (hP : Symmetric P) (hc : (products P \ fan A M B).card≤1) :
    Tight (doubled P) (doubled A) (doubled M) (doubled B) (α+α) (β+β) := by
  refine singleton_rows o.double ha hb ?_
  intro z hz
  obtain ⟨v,hv,w,hw,hne,rfl⟩ := (mem_products (power_unit o.unit 2)).mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  have hne' : (-x)^2≠y^2 := by rwa [neg_sq]
  rw [←mul_pow]
  by_cases hf : x*y∈fan A M B
  · exact o.folded_member ha hb hx hy hne hf
  have ht : (-x)*y∈fan A M B := by
    by_contra hh
    have he := card_le_one_iff.mp hc
      (mem_sdiff.mpr ⟨included o.unit (hP _ hx) hy (fun he => hne' (congrArg (·^2) he)),hh⟩)
      (mem_sdiff.mpr ⟨included o.unit hx hy (fun he => hne (congrArg (·^2) he)),hf⟩)
    exact unit_ne (o.unit _ hx) (neg_eq_self.mp (mul_right_cancel₀ (unit_ne (o.unit _ hy)) he))
  simpa only [neg_mul,neg_sq] using o.folded_member ha hb (hP _ hx) hy hne' ht

theorem pair_square (hm : 3≤Corona.classes M) (he : (products P).card+3≤2*P.card)
    (ha : A.card=2) (hb : B.card=2) (hc : (A*B).card=2) :
    (P*P).card<2*P.card := by
  have hA := small_symmetric o.unA o.unB ha hb hc
  have hB := small_symmetric o.unB o.unA hb ha (by rwa [mul_comm])
  have h₁ := small_two o.unA ha
  have h₂ := small_two o.unB hb
  have h₃ := o.left_le
  have h₄ := o.right_le
  have h₅ := o.budget he
  have h₆ := paired_even (unit_product o.unA o.unM) (paired_product hA)
  have h₇ := paired_even (unit_product o.unB o.unM) (paired_product hB)
  rw [Nat.even_iff] at h₆ h₇
  have hs : Symmetric M := by
    obtain ⟨x,hx⟩ := o.left
    intro z hz
    have ht := fixed_mul o.unA (M:=M) (by omega) (hA _ hx) hx hz
    rwa [neg_div,div_self (unit_ne (o.unA _ hx)),neg_one_mul] at ht
  have hP : Symmetric P := by
    rw [o.join]
    intro z hz
    simp only [mem_union] at hz ⊢
    exact hz.imp (fun h => h.imp (hA _) (hs _)) (hB _)
  have hi : (products P \ fan A M B).card≤1 := by
    have := card_sdiff_add_card_eq_card o.fan_sub
    have := o.card
    have := o.fan_card
    omega
  have ht := o.folded_tight (doubled_one o.unA ha hA) (doubled_one o.unB hb hB) hP hi
  obtain ⟨a,b,x,y,w⟩ := ht.walk_of_phases (by
    rw [doubled,classes_pow o.unM (by decide)];exact hm)
  have hsub : ∀ z∈M,z*z∈products P := by
    intro z hz
    apply doubled_lift o.unit hP
    rw [mul_pow]
    exact w.diagonal (mem_image_of_mem _ hz)
  have := o.hole_bound hsub
  have := doubled_holes o.unA ha hA
  have := doubled_holes o.unB hb hB
  omega

end Rows

end Directions.BandGap.Lift.Drop.Gram.Three
