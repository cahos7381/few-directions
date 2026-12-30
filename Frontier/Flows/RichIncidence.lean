/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichMotion

/-!
# Rich homotheties via incidence bounds in one-dimensional projection
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion _root_.Directions.ST

variable {G : Finset Motion}

def proj (a : ℝ) (z : ℂ) : ℝ := z.re + a*z.im

theorem projection (P : Finset ℂ) : ∃ a : ℝ, Set.InjOn (proj a) ↑P := by
  let f := fun p : ℂ × ℂ => (p.2.re-p.1.re)/(p.1.im-p.2.im)
  obtain ⟨a,ha⟩ := exists_notMem ((P ×ˢ P).image f)
  refine ⟨a,?_⟩
  intro x hx y hy he
  unfold proj at he
  by_cases hi : x.im = y.im
  · rw [hi] at he
    exact Complex.ext (add_right_cancel he) hi
  exfalso
  apply ha
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,(div_eq_iff (sub_ne_zero.mpr hi)).mpr
    (by dsimp;linarith)⟩

def visits (P : Finset ℂ) (G : Finset Motion) :=
  (G ×ˢ P).filter fun v => v.1.act v.2 ∈ P

theorem visit_bound (P : Finset ℂ) (G : Finset Motion) (ht : 0 < t) :
    t^2*(visits P G).card ≤ t^2*P.card^2 + 3*t^3*G.card + P.card^4 := by
  obtain ⟨a,ha⟩ := projection (P ∪ G.image offset)
  let pt := fun q : ℂ × ℂ => Complex.mk (proj a q.1) (proj a q.2)
  let ln := fun g : Motion => Complex.mk g.scale (-(proj a g.offset))
  let Φ := fun v : Motion × ℂ => (ln v.1,pt (v.2,v.1.act v.2))
  let U := (P ×ˢ P).image pt
  let V := G.image ln
  have h₁ : (visits P G).card ≤ inc U V := by
    apply card_le_card_of_injOn Φ
    · rintro ⟨g,x⟩ h
      obtain ⟨hg,hx⟩ := mem_product.mp (mem_filter.mp h).1
      refine hits_iff.mpr ⟨mem_image_of_mem _ hg,mem_image_of_mem _ (mem_product.mpr
        ⟨hx,(mem_filter.mp h).2⟩),?_⟩
      simp only [Hit,ST.val,ln,pt,act,proj,Complex.add_re,Complex.add_im,Complex.smul_re,
        Complex.smul_im,smul_eq_mul]
      ring
    rintro ⟨g,x⟩ hv ⟨h,y⟩ hw he
    obtain ⟨hg,hx⟩ := mem_product.mp (mem_filter.mp hv).1
    obtain ⟨hh,hy⟩ := mem_product.mp (mem_filter.mp hw).1
    obtain ⟨hl,hp⟩ := Prod.mk.inj he
    have ho : proj a g.offset = proj a h.offset := neg_injective (congrArg Complex.im hl)
    exact Prod.ext (Motion.ext (congrArg Complex.re hl)
      (ha (mem_union_right _ (mem_image_of_mem _ hg))
        (mem_union_right _ (mem_image_of_mem _ hh)) ho))
      (ha (mem_union_left _ hx) (mem_union_left _ hy) (congrArg Complex.re hp))
  have h₂ : U.card ≤ P.card^2 :=
    card_image_le.trans_eq (by rw [card_product,sq])
  have h₃ : V.card ≤ G.card := card_image_le
  apply le_trans ((Nat.mul_le_mul_left _ h₁).trans (incidence_dual U V ht))
  rw [show P.card^4 = (P.card^2)^2 by ring]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₂)
    (Nat.mul_le_mul_left _ h₃)) (Nat.pow_le_pow_left h₂ _)

/-- It is enough to assume a lower bound on average over the family. -/
theorem rich_card (hc : 0 < C) (hn : 6*C ≤ P.card)
    (hi : P.card*G.card ≤ C*(visits P G).card) :
    G.card ≤ 290*C^3*P.card := by
  let t := P.card/(6*C)
  have ht : 0 < t := Nat.div_pos hn (by omega)
  have h₁ : t*(6*C) ≤ P.card := Nat.div_mul_le_self ..
  have h₂ : P.card ≤ 12*C*t := by
    have h := Nat.lt_mul_div_succ P.card (show 0 < 6*C by omega)
    change P.card < 6*C*(t+1) at h
    linarith only [h,Nat.mul_le_mul_left C ht]
  have h₃ : P.card^4 ≤ 144*C^2*t^2*P.card^2 := by
    linarith only [Nat.mul_le_mul_right (P.card^2) (Nat.pow_le_pow_left h₂ 2)]
  have h₄ := visit_bound P G ht
  have hp : 0 < P.card := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2*P.card by positivity)
  linarith only [Nat.mul_le_mul_left (2*t^2) hi,Nat.mul_le_mul_left (2*C) h₄,
    Nat.mul_le_mul_right (t^2*G.card) h₁,Nat.mul_le_mul_left (2*C) h₃,
    Nat.mul_le_mul_right (2*C*t^2*P.card^2) (Nat.pow_le_pow_left (show 1 ≤ C by omega) 2)]

end Directions.BandGap.Lift.Rich
