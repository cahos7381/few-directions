module

public import Directions.Reduction.BladeExact

/-!
# A homogeneous linear system with two unknowns per point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blade

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b : ℂ} {t c d u v : ℝ} {n m k : ℕ}
  {W : ℂ → ℝ[X]}


def Active (P : Finset ℂ) (U V : ℂ → ℝ) :=
  ∃ x ∈ P, U x ≠ 0 ∨ V x ≠ 0

def Edges (P : Finset ℂ) (U V : ℂ → ℝ) :=
  ∀ x ∈ P, ∀ y ∈ P, (x.re-y.re)*(U x + U y) + (x.im-y.im)*(V x + V y) = 0

def Kernel (P : Finset ℂ) := ∃ U V, Active P U V ∧ Edges P U V

theorem normal_zero (hp : Regular P) (hn : 3 ≤ P.card) (ha : a ∈ P)
    (he : ∀ y ∈ P, a ≠ y → u + v * slope a y = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
    (show 1 < (P.erase a).card by rw [card_erase_of_mem ha];omega)
  have hn' := fun h => hxy (slope_injective hp ha hx hy h)
  obtain ⟨hxa,hx⟩ := mem_erase.mp hx
  obtain ⟨hya,hy⟩ := mem_erase.mp hy
  have hx' := he x hx hxa.symm
  have hy' := he y hy hya.symm
  have hv : v = 0 := (mul_eq_zero.mp (show v*(slope a x-slope a y) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hn')
  exact ⟨by rw [hv] at hx';simpa using hx',hv⟩

theorem line_zero (hp : Regular P) (hn : 3 ≤ P.card)
    (he : ∀ x ∈ P, u*x.re + v*x.im + c = 0) : u = 0 ∧ v = 0 ∧ c = 0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
  have h (y) (hy : y ∈ P) (hey : a ≠ y) : u + v * slope a y = 0 := by
    apply (mul_eq_zero.mp (show (a.re-y.re)*(u+v*slope a y) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hp.re_ne ha hy hey))
    linear_combination he a ha - he y hy + v * gap_eq (hp.re_ne ha hy hey)
  obtain ⟨hu,hv⟩ := normal_zero hp hn ha h
  exact ⟨hu,hv,by simpa [hu,hv] using he a ha⟩

theorem gradient (hp : Regular P) (hn : 3 ≤ P.card) (hq : OnConic P) : Kernel P := by
  obtain ⟨A,B,C,D,E,F,hpos,he⟩ := hq
  let U := fun x : ℂ => 2*A*x.re+B*x.im+D
  let V := fun x : ℂ => B*x.re+2*C*x.im+E
  refine ⟨U,V,?_,?_⟩
  · by_contra h
    unfold Active at h
    push Not at h
    obtain ⟨hA,hB,hD⟩ := line_zero hp hn (fun x hx => (h x hx).1)
    obtain ⟨-,hC,hE⟩ := line_zero hp hn (fun x hx => (h x hx).2)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
    have ha' : A = 0 := by linarith
    have hc' : C = 0 := by linarith
    have hf : F = 0 := by simpa [ha',hB,hc',hD,hE] using he a ha
    simp [ha',hB,hc',hD,hE,hf] at hpos
  intro x hx y hy
  unfold U V
  linear_combination 2 * he x hx - 2 * he y hy

def form (U V : ℂ → ℝ) (x : ℂ) : ℝ[X] := C (U x) + C (V x) * X

theorem evaluated {U V : ℂ → ℝ} (a : ℂ) (t : ℝ) :
    (form U V a).eval t = U a + V a * t := by simp [form]

theorem agree {U V : ℂ → ℝ} (hp : Regular P) (he : Edges P U V) :
    Agreement P (form U V) := by
  constructor
  intro a ha b hb hne
  rw [evaluated,evaluated]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hp.re_ne ha hb hne))
  linear_combination he a ha b hb + (V a + V b) * gap_eq (hp.re_ne ha hb hne)

theorem kernel_conic (hp : Regular P) (hn : 3 ≤ P.card) (hk : Kernel P) : OnConic P := by
  obtain ⟨U,V,⟨a,ha,h⟩,he⟩ := hk
  have hex : ∃ b ∈ P, a ≠ b ∧ (form U V a).eval (slope a b) ≠ 0 := by
    by_contra! h'
    simp only [evaluated] at h'
    obtain ⟨hu,hv⟩ := normal_zero hp hn ha h'
    simp [hu,hv] at h
  obtain ⟨b,hb,hne,hz⟩ := hex
  apply enough hp (agree hp he) _ hn ha hb hne hz
  intro x _
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))

theorem kernel_iff (hp : Regular P) (hn : 3 ≤ P.card) : Kernel P ↔ OnConic P :=
  ⟨kernel_conic hp hn,gradient hp hn⟩

end Blade

end Directions
