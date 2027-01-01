/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderStretch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

def fromMap {P Q : Finset ℂ} (g : ℂ → ℂ) (hg : ∀ x ∈ P, g x ∈ Q)
    (hin : Set.InjOn g ↑P) (hc : P.card = Q.card) : P ≃ Q :=
  Equiv.ofBijective (fun x => ⟨g x,hg _ x.property⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simpa using hc⟩
    intro a b e
    exact Subtype.ext (hin a.property b.property (congrArg Subtype.val e)))

namespace TwoAxes

open Complex

variable {A A' B B' : Finset ℝ} {P Q : Finset ℂ} {x y a b u v u' v' : ℂ}
  {f g : ℝ → ℝ}

theorem coordinates (hx : x ∈ axesModel A B) : Middle A x.re ∧ Middle B x.im := by
  rcases model_cases hx with ⟨t,ht,rfl⟩|hx|hx
  · simpa using And.intro ht (show Middle B 0 from Or.inl rfl)
  · obtain ⟨t,ht,rfl⟩ := mem_shaft.mp hx
    simp [Middle,ht]
  obtain ⟨t,ht,he⟩ := mem_shaft.mp hx
  rw [neg_eq_iff_eq_neg.mp he]
  simp [Middle,ht]

theorem continues (ha : Middle A x.re) (hb : Middle B x.im) (hz : x.re=0 ∨ x.im=0) :
    x ∈ axesModel A B := by
  rcases hz with hz|hz
  · have he : x = x.im • I := by apply Complex.ext <;> simp [hz]
    rw [he]
    rcases hb with e|hx|hx
    · rw [e,zero_smul];exact origin_model ..
    · exact outer_mem A (mem_shaft.mpr ⟨_,hx,rfl⟩)
    have ht := neg_doubled (outer_mem A (mem_shaft.mpr ⟨_,hx,rfl⟩))
    rwa [neg_smul,neg_neg] at ht
  have he : x = x.re • (1:ℂ) := by apply Complex.ext <;> simp [hz]
  rw [he]
  rcases ha with e|hx|hx
  · rw [e,zero_smul];exact origin_model ..
  · exact arm_mem _ hx
  have ht := neg_doubled (arm_mem (shaft B) hx)
  rwa [neg_smul,neg_neg] at ht

def act (f g : ℝ → ℝ) (z : ℂ) : ℂ := ⟨f z.re,g z.im⟩

theorem applies (hf : Warp A A' f) (hg : Warp B B' g) (hx : x ∈ axesModel A B) :
    act f g x ∈ axesModel A' B' := by
  obtain ⟨ha,hb⟩ := coordinates hx
  refine continues (hf.map_middle ha) (hg.map_middle hb) ?_
  change f x.re=0 ∨ g x.im=0
  rcases FamilyKey.axes_case hx with h|h
  · exact Or.inl (by rw [h,hf.zero])
  exact Or.inr (by rw [h,hg.zero])

theorem injects (hf : Warp A A' f) (hg : Warp B B' g) :
    Set.InjOn (act f g) (↑(axesModel A B) : Set ℂ) := by
  intro x hx y hy h
  obtain ⟨ha,hb⟩ := coordinates hx
  obtain ⟨hc,hd⟩ := coordinates hy
  exact Complex.ext ((hf.equal ha hc).mp (congrArg Complex.re h))
    ((hg.equal hb hd).mp (congrArg Complex.im h))

structure Arrow (A B : Finset ℝ) (f g : ℝ → ℝ) (u v : ℂ) : Prop where
  horizontal : signReal u.re = signReal v.re
  vertical : signReal u.im = signReal v.im
  both : u.re ≠ 0 → u.im ≠ 0 →
    Middle A u.re ∧ Middle B u.im ∧ f u.re = v.re ∧ g u.im = v.im

theorem arrow (hf : Warp A A' f) (hg : Warp B B' g)
    (hx : x ∈ axesModel A B) (hy : y ∈ axesModel A B) :
    Arrow A B f g (x-y) (act f g x-act f g y) := by
  obtain ⟨ha,hb⟩ := coordinates hx
  obtain ⟨hc,hd⟩ := coordinates hy
  refine ⟨hf.sign ha hc,hg.sign hb hd,?_⟩
  intro hr hi
  simp only [sub_re,sub_im,act] at hr hi ⊢
  rcases FamilyKey.axes_case hx with hx|hx <;> rcases FamilyKey.axes_case hy with hy|hy
  · exact (hr (by rw [hx,hy,sub_self])).elim
  · simpa only [hx,hy,zero_sub,sub_zero,hf.zero,hg.zero,hf.odd y.re,and_true] using
      And.intro hc.neg hb
  · simpa only [hx,hy,zero_sub,sub_zero,hf.zero,hg.zero,hg.odd y.im,and_true] using
      And.intro ha hd.neg
  exact (hi (by rw [hx,hy,sub_self])).elim

theorem Arrow.paired (h : Arrow A B f g u u') (k : Arrow A B f g v v')
    (hc : CompatibleScale A B f g) : signReal (det u v) = signReal (det u' v') := by
  have hs : signReal (u.re*v.im) = signReal (u'.re*v'.im) := by
    rw [sign_mul,sign_mul,h.horizontal,k.vertical]
  have ht : signReal (v.re*u.im) = signReal (v'.re*u'.im) := by
    rw [sign_mul,sign_mul,k.horizontal,h.vertical]
  rw [det,det,mul_comm u.im,mul_comm u'.im]
  by_cases ha : u.re*v.im = 0
  · have he := signReal_zero.mp (hs.symm.trans (signReal_zero.mpr ha))
    rw [ha,he,zero_sub,zero_sub,←neg_one_mul,←neg_one_mul (v'.re*u'.im),
      sign_mul,System.sign_mul (-1) (v'.re*u'.im),ht]
  by_cases hb : v.re*u.im = 0
  · have he := signReal_zero.mp (ht.symm.trans (signReal_zero.mpr hb))
    rw [hb,he,sub_zero,sub_zero,hs]
  obtain ⟨hu,hv,he,hj⟩ := h.both (left_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)
  obtain ⟨hw,hz,hp,hq⟩ := k.both (left_ne_zero_of_mul hb) (right_ne_zero_of_mul ha)
  rw [hc _ hu _ hz _ hw _ hv,he,hj,hp,hq]

theorem lift (hf : Warp A A' f) (hg : Warp B B' g) (hc : CompatibleScale A B f g) :
    ChordOrder (axesModel A B) (axesModel A' B') := by
  have hv : (axesModel A B).card = (axesModel A' B').card := by
    rw [axes_card hf.source hg.source,axes_card hf.target hg.target,hf.card,hg.card]
  let e := fromMap (P:=axesModel A B) (Q:=axesModel A' B') (act f g)
    (fun _ => applies hf hg) (injects hf hg) hv
  refine ⟨e,1,one_mul _,?_⟩
  intro a b c d
  rw [one_mul]
  exact (arrow hf hg b.property a.property).paired (arrow hf hg d.property c.property) hc

theorem pencil (ha : Pos A) (hb : Pos A') (h : A.card = A'.card) :
    ChordOrder (axesModel A {1}) (axesModel A' {1}) := by
  obtain ⟨f,hf⟩ := Warp.exists_of_card ha hb h
  exact lift hf (Warp.refl FamilyKey.based_unit.pos) (pencil_scale hf)

theorem cross {q t : ℝ} (hq : 1 < q) (ht : 1 < t) (m n : ℕ) :
    ChordOrder (axesModel (powers q m) (powers q n)) (axesModel (powers t m) (powers t n)) :=
  lift (Stretch.stretch hq ht m) (Stretch.stretch hq ht n)
    (Stretch.compatible _ _ (div_pos (Real.log_pos ht) (Real.log_pos hq)))

end TwoAxes

end OrderTypes

end Directions.Critical
