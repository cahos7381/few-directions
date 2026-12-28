module

public import Directions.Margin.TorsionGraph

/-!
# Linear and quadratic substitutions on a fractional linear graph
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion.Form

open Polynomial
variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form}

theorem compare (hi : Set.InjOn x ↑S) (hj : Set.InjOn y ↑S)
    (ht : G.Top) (hc : 2 < S.card)
    (hf : ∀ i ∈ S, F.Holds (x i) (y i)) (hg : ∀ i ∈ S, G.Holds (x i) (y i)) :
    ∀ t w, G.Holds t w → F.Holds t w := by
  have hp : G.Proper := proper_of_many (by decide : 0 < 1) hc hi hj ht
    (by simpa only [pow_one] using hg)
  let P := (C F.a * X + C F.b)*(C G.c * X + C G.d) -
    (C G.a*X+C G.b)*(C F.c*X+C F.d)
  have hd : P.natDegree ≤ 2 := by unfold P;compute_degree
  have hz : P = 0 := by
    apply vanish P hi (hd.trans_lt hc)
    intro i hi
    simp only [P,eval_sub,eval_mul,eval_X,eval_add,eval_C]
    have h := hf i hi
    have h' := hg i hi
    unfold Holds at h h'
    linear_combination (G.a*x i+G.b)*h - (F.a*x i+F.b)*h'
  intro t w he
  have h : eval t P = 0 := by rw [hz,eval_zero]
  simp only [P,eval_sub,eval_mul,eval_X,eval_add,eval_C] at h
  apply mul_left_cancel₀ (hp.den he)
  unfold Holds at he
  linear_combination h + (F.a*t+F.b)*he

theorem not_both (hf : F.Proper) (hm : F.Mixed) (h₁ : F.a*F.b = 0)
    (h₂ : F.c*F.d = 0) : False := by
  rcases mul_eq_zero.mp h₁ with ha|hb <;> rcases mul_eq_zero.mp h₂ with hc|hd
  · exact hf (by rw [ha,hc,zero_mul,mul_zero])
  · exact (hm.1.resolve_left (not_not.mpr ha)) hd
  · exact (hm.2.resolve_left (not_not.mpr hb)) hc
  · exact hf (by rw [hb,hd,mul_zero,zero_mul])

theorem squared (hi : Set.InjOn x ↑S) (hj : Set.InjOn y ↑S)
    (ht : G.Top) (h₀ : F.Proper) (hm : F.Mixed)
    (hf : ∀ i ∈ S, F.Holds (x i) (y i)) (hg : ∀ i ∈ S, G.Holds (x i^2) (y i^2)) :
    S.card ≤ 4 := by
  by_contra! hc
  have hp : G.Proper := proper_of_many (by decide : 0 < 2) hc hi hj ht hg
  let P := (C F.a * X + C F.b)^2*(C G.c * X^2 + C G.d) -
    (C G.a*X^2+C G.b)*(C F.c*X+C F.d)^2
  have hd : P.natDegree ≤ 4 := by unfold P;compute_degree
  have hz : P = 0 := by
    apply vanish P hi (hd.trans_lt hc)
    intro i hi
    simp only [P,eval_sub,eval_mul,eval_X,eval_add,eval_C,eval_pow]
    have h := hf i hi
    have h' := hg i hi
    unfold Holds at h h'
    linear_combination (G.a*x i^2+G.b)*((F.a*x i+F.b)*y i+(F.c*x i+F.d))*h -
      (F.a*x i+F.b)^2*h'
  have he (t : ℂ) :
      (F.a*t+F.b)^2*(G.c*t^2+G.d)-(G.a*t^2+G.b)*(F.c*t+F.d)^2 = 0 := by
    have h : eval t P = 0 := by rw [hz,eval_zero]
    simpa [P] using h
  have h₁ : F.a*F.b*G.c-G.a*F.c*F.d = 0 := by
    linear_combination (he 2 - he (-2) - 2*he 1 + 2*he (-1))/24
  have h₂ : F.a*F.b*G.d-G.b*F.c*F.d = 0 := by
    linear_combination (he 1-he (-1))/4-h₁
  apply not_both h₀ hm
  · apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
    linear_combination G.a*h₂-G.b*h₁
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
  linear_combination G.c*h₂-G.d*h₁

theorem test (hi : Set.InjOn x ↑T) (hj : Set.InjOn y ↑T) (hf : F.Proper) (hm : F.Mixed)
    (he : ∀ i ∈ T, F.Holds (x i) (y i)) (ht : G.Top) : Test T x y F.Holds G.Holds 4 where
  linear a d ha hd S hs hc hg t w hw := by
    exact compare (hi.mono (coe_subset.mpr hs)) (hj.mono (coe_subset.mpr hs))
      (ht.scale ha hd) (by omega) (fun i h => he i (hs h)) (fun i h => scale_iff.mpr (hg i h))
      t w (scale_iff.mpr hw)
  square a d ha hd S hs hg :=
    squared (hi.mono (coe_subset.mpr hs)) (hj.mono (coe_subset.mpr hs))
      (ht.scale ha hd) hf hm (fun i h => he i (hs h)) (fun i h => scale_iff.mpr (hg i h))

theorem moved {h e : ℕ} (hh : 0 < h) (hc : e.Coprime h) (ht : F.Top) :
    ∃ G : Form, G.Top ∧ ∀ x ∈ roots h, ∀ y ∈ roots h, F.Holds x y → G.Holds (x^e) (y^e) := by
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℂ, z ≠ 0 ∧ (z = F.a ∨ z = F.b) := by
    rcases ht with ha|hb
    · exact ⟨_,ha,Or.inl rfl⟩
    exact ⟨_,hb,Or.inr rfl⟩
  obtain ⟨f,hf,he⟩ := transport hh hc hz
  refine ⟨⟨f F.a,f F.b,f F.c,f F.d⟩,?_,?_⟩
  · rcases hz' with rfl|rfl
    · exact Or.inl (hf.trans_ne one_ne_zero)
    exact Or.inr (hf.trans_ne one_ne_zero)
  intro x hx y hy hxy
  have h : x*(y*F.a)+y*F.b = x*F.c+F.d := by
    unfold Holds at hxy
    linear_combination hxy
  have ht := congrArg f h
  rw [map_add,map_add,he x hx,he y hy,he y hy,he x hx] at ht
  simp only [Holds]
  linear_combination ht

theorem moves (hi : Set.InjOn x ↑T) (hj : Set.InjOn y ↑T) (hf : F.Proper) (hm : F.Mixed)
    (he : ∀ i ∈ T, F.Holds (x i) (y i)) : Moves T x y F.Holds 4 := by
  intro h e u v hh hc hu hv a
  obtain ⟨G,ht,hg⟩ := moved hh hc (hf.top.scale (inv_ne_zero hu) (inv_ne_zero hv))
  refine ⟨G.Holds,test hi hj hf hm he ht,?_⟩
  intro i h
  apply hg _ (a i h).1 _ (a i h).2
  rw [scale_iff,inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
  exact he i h

end Torsion.Form

end Directions
