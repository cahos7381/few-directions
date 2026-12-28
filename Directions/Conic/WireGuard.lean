module

public import Directions.Conic.WireAdjacent

/-!
# Protecting the branch along the whole intervening angular interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}

def PencilSigns (H : Coeff) (p : ℂ) (α β : ℝ) :=
  Same ((den H).eval α) ((den H).eval β) ∧
  Same ((tangent H p).eval α) ((tangent H p).eval β) ∧
  Same ((Pencil.vertical H p).eval α) ((Pencil.vertical H p).eval β)

theorem guard_six (H : Coeff) (p : ℂ) : Guard 6 (PencilSigns H p) :=
  (quad_guard (den H)).and ((quad_guard (tangent H p)).and (quad_guard (Pencil.vertical H p)))

theorem secant_nonzero (hP : Regular P) (hh : H≠0) (hg : General X) (hs : X⊆P)
    (hz : ∀ x∈X, eval x H=0) (hp : p∈X)
    (hd : Distinct X Q 193) (hn : ∀ i≤193, Q i≠p)
    (ho : Sorted (slope p ∘ Q) 193)
    (hu : ∀ i≤193, PencilSigns H p (slope p (Q 0)) (slope p (Q i))) :
    let t := slope p (Q 0)
    (den H).eval t≠0 ∧ (tangent H p).eval t≠0 ∧
      (H 2=0 → (Pencil.vertical H p).eval t≠0) := by
  let F := slope p ∘ Q
  have hc : 3≤X.card := le_trans (by decide) hd.size
  have he (i) (hi : i≤193) :=
    hP.re_ne (hs (hd.mem _ hi)) (hs hp) (hn i hi)
  have hv : (den H).eval (F 0)≠0 := by
    intro hf
    have hy (i) (hi : i≤193) : (den H).eval (F i)=0 :=
      by_contra fun h => (hu _ hi).1.nz.mpr h hf
    have h := quadratic_vanish (a:=H 2) (b:=H 1) (c:=H 0)
      (ho 0 1 (by decide) (by decide)).ne (ho 0 2 (by decide) (by decide)).ne
      (ho 1 2 (by decide) (by decide)).ne hf (hy 1 (by decide)) (hy 2 (by decide))
    exact leading hh hg hz hc h.1 h.2.1 h.2.2
  refine ⟨hv,?_,?_⟩
  · have hi : (point H p (F 0)).re≠p.re := by
      change (point H p (slope p (Q 0))).re≠p.re
      rw [point_at (hz _ hp) (hz _ (hd.mem 0 (by decide))) (he 0 (by decide)) hv]
      exact he _ (by decide)
    have hh : -(tangent H p).eval (F 0)≠0 :=
      (point_re hv).symm ▸ mul_ne_zero (sub_ne_zero.mpr hi) hv
    exact neg_ne_zero.mp hh
  intro h₂ hv₀
  have hw (i) (hi : i≤193) : Q i∈X.filter (fun z => (slopeY H).eval z.re=0) := by
    have hw₀ : (Pencil.vertical H p).eval (F i)=0 :=
      by_contra fun h => (hu _ hi).2.2.nz.mpr h hv₀
    have hv' := (hu i hi).1.nz.mp hv
    have hr := (pencil_eq (hz _ hp) (hz _ (hd.mem _ hi)) (he _ hi)).2
    change dy H (Q i)*(den H).eval (F i)=(Pencil.vertical H p).eval (F i) at hr
    rw [hw₀,dy_eval,h₂,mul_zero,zero_mul,zero_add] at hr
    exact mem_filter.mpr ⟨hd.mem _ hi,(mul_eq_zero.mp hr).resolve_right hv'⟩
  have hl := (Equation.vertical h₂ hh (fun _ hx _ hy => hP.sep (hs hx) (hs hy)) hz).resolve_right
    (by omega)
  exact hl.not_gt (one_lt_card.mpr ⟨_,hw 1 (by decide),_,hw 0 (by decide),hd.ne (by decide) (by decide)⟩)

theorem sign_corridor (hP : Regular P) (hx : Full P X) (hp : p∈X)
    (hd : Distinct X Q 193) (hn : ∀ i≤193, Q i≠p)
    (ho : Sorted (slope p ∘ Q) 193)
    (hu : ∀ a b, slope p (Q 0)≤a → a≤b → b≤slope p (Q 193) →
      PencilSigns (formula P X) p a b) :
    Corridor (formula P X) p (slope p (Q 96)) (slope p (Q 97)) := by
  have hm (i j) (hij : i≤j) (hj : j≤193) : slope p (Q i)≤slope p (Q j) := ho.mono _ _ hij hj
  obtain ⟨hv,ht,hw⟩ := secant_nonzero hP (formula_spec hx).1 (hP.gen.mono hx.sub) hx.sub
    (fun _ h => eval_formula hx h) hp hd hn ho
    (fun i hi => hu _ _ le_rfl (hm _ _ (by omega) hi) (hm _ _ hi le_rfl))
  intro t hh
  have ha := hm 0 96 (by decide) (by decide)
  have hb := hh.2.trans (hm 97 193 (by decide) le_rfl)
  obtain ⟨h₁,h₂,h₃⟩ := hu _ _ le_rfl (ha.trans hh.1) hb
  obtain ⟨h₄,_,h₅⟩ := hu _ _ ha hh.1 hb
  exact ⟨h₁.nz.mp hv,h₂.nz.mp ht,fun hz => h₃.nz.mp (hw hz),h₅.div h₄⟩

theorem branch_guard (hP : Regular P) (hx : Full P X) (hp : p∈X)
    (hd : Distinct X Q 193) (he : ∀ i≤193, Edge P (s+i) p (Q i))
    (hg : ∀ a b, slope p (Q 0)≤a → a≤b → b≤slope p (Q 193) →
      PencilSigns (formula P X) p a b) :
    ∃ b, EmptyArc P (rail (formula P X) b) (Q 96) (Q 97) := by
  have ho : Sorted (slope p ∘ Q) 193 :=
    fun i j hij hj => (he i (by omega)).tick_lt (he _ hj) (by omega)
  have hc := sign_corridor hP hx hp hd (fun i hi => (he _ hi).ne.symm) ho hg
  exact adjacent hP (eval_formula hx hp) (eval_formula hx (hd.mem _ (by decide)))
    (eval_formula hx (hd.mem _ (by decide))) (he 96 (by decide)) (he 97 (by decide)) hc

end Wiring

end Directions
