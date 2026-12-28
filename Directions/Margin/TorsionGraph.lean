module

public import Directions.Margin.TorsionDescent
public import Directions.Occupancy.DoubleFan

/-!
# Fractional linear graphs and two elementary elimination tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

open Polynomial

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {u v : ℂ}

/-- Count roots using an injectively parametrised first coordinate. -/
theorem vanish (P : ℂ[X]) (hi : Set.InjOn x ↑S)
    (hd : P.natDegree < S.card) (he : ∀ i ∈ S, P.eval (x i) = 0) : P = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (S.image x) _
    (by rwa [card_image_of_injOn hi])
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact he i hi

theorem few_zeros (P : ℂ[X]) (hp : P ≠ 0) (hi : Set.InjOn x ↑S)
    (he : ∀ i ∈ S, P.eval (x i) = 0) : S.card ≤ P.natDegree :=
  le_of_not_gt fun hc => hp (vanish P hi hc he)

structure Form where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

namespace Form

def Holds (F : Form) (x y : ℂ) : Prop := (F.a*x+F.b)*y = F.c*x+F.d

def Top (F : Form) : Prop := F.a ≠ 0 ∨ F.b ≠ 0

def Proper (F : Form) : Prop := F.a*F.d ≠ F.b*F.c

def Mixed (F : Form) : Prop := (F.a ≠ 0 ∨ F.d ≠ 0) ∧ (F.b ≠ 0 ∨ F.c ≠ 0)

def scale (F : Form) (u v : ℂ) : Form := ⟨F.a*u*v,F.b*v,F.c*u,F.d⟩

variable {F G : Form} {t w : ℂ}

theorem scale_iff : (F.scale u v).Holds t w ↔ F.Holds (u*t) (v*w) := by
  simp only [Holds,scale]
  ring_nf

theorem Top.scale (hf : F.Top) (hu : u ≠ 0) (hv : v ≠ 0) : (F.scale u v).Top := by
  rcases hf with h|h
  · exact Or.inl (mul_ne_zero (mul_ne_zero h hu) hv)
  exact Or.inr (mul_ne_zero h hv)

theorem Proper.top (hf : F.Proper) : F.Top := by
  unfold Top
  by_contra! h
  exact hf (by rw [h.1,h.2,zero_mul,zero_mul])

theorem Proper.den (hf : F.Proper) (he : F.Holds t w) : F.a*t+F.b ≠ 0 := by
  intro e
  apply hf
  unfold Holds at he
  linear_combination -F.a*he + (F.a*w-F.c)*e

theorem Proper.unique (hf : F.Proper) (he : F.Holds t w) (he' : F.Holds t v) : w = v :=
  mul_left_cancel₀ (hf.den he) (he.trans he'.symm)

theorem Proper.inject (hf : F.Proper) (he : F.Holds t w) (he' : F.Holds u w) : t = u := by
  have hd : F.a*w-F.c ≠ 0 := by
    intro h
    apply hf
    unfold Holds at he
    linear_combination -F.a*he+(F.a*t+F.b)*h
  apply mul_left_cancel₀ hd
  unfold Holds at he he'
  linear_combination he-he'

theorem line_zero {a b : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k)
    (hi : Set.InjOn x ↑S) (he : ∀ i ∈ S, a * x i^k + b = 0) : S.card ≤ k := by
  let P : ℂ[X] := C a*X^k+C b
  have h : P ≠ 0 := by
    intro e
    have h := congrArg (fun W : ℂ[X] => W.coeff k) e
    simp [P,coeff_C,hk.ne'] at h
    exact ha h
  have hd : P.natDegree ≤ k := by
    exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) (by simp)
  exact (few_zeros P h hi fun i hi => by simpa [P] using he i hi).trans hd

theorem proper_of_many {k : ℕ} (hk : 0 < k) (hc : 2*k < S.card)
    (hi : Set.InjOn x ↑S) (hj : Set.InjOn y ↑S)
    (hf : F.Top) (he : ∀ i ∈ S, F.Holds (x i^k) (y i^k)) : F.Proper := by
  classical
  intro h
  by_cases ha : F.a = 0
  · have hb := hf.resolve_left (not_not.mpr ha)
    have h₀ : F.c = 0 := (mul_eq_zero.mp (by rw [←h,ha,zero_mul] : F.b*F.c = 0)).resolve_left hb
    have h₁ := line_zero (b := -F.d) hb hk hj fun i hi => by
      have hm := he i hi
      simpa [Holds,ha,h₀,←sub_eq_add_neg,sub_eq_zero] using hm
    omega
  let U := S.filter (fun i => F.a*x i^k+F.b = 0)
  have hu := line_zero ha hk (hi.mono (show (↑U : Set ι) ⊆ ↑S from coe_subset.mpr (filter_subset ..)))
    fun i hi => (mem_filter.mp hi).2
  have hv := line_zero (b := -F.c) ha hk (hj.mono
    (show (↑(S \ U) : Set ι) ⊆ ↑S from coe_subset.mpr sdiff_subset)) (by
      intro i hi
      obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
      have h₀ : F.a*x i^k+F.b ≠ 0 := fun e => hni (mem_filter.mpr ⟨hi,e⟩)
      have h₁ := he i hi
      apply (mul_eq_zero.mp _).resolve_left h₀
      unfold Holds at h₁
      linear_combination F.a*h₁+h)
  rw [card_sdiff_of_subset (show U ⊆ S from filter_subset ..)] at hv
  omega

end Form

end Torsion

end Directions
