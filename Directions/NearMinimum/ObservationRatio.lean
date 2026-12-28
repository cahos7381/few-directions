module

public import Directions.NearMinimum.ObservationPair

/-!
# Equal base directions and two matching rays fix a normalized displacement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}

theorem factor (hx : x ≠ 0) (hy : y ≠ 0) (he : ray x = ray y) :
    ∃ t : ℝ, t ≠ 0 ∧ x = t • y := by
  obtain ⟨t,ht⟩ := (code_eq_iff hx hy).mp ((ray_eq_iff hx hy).mp he)
  exact ⟨t,fun h => hx (by rw [←ht,h,zero_smul]),ht.symm⟩

theorem coefficient {t s : ℝ} (hd : det x y ≠ 0) (hh : t • x = s • y) : t=0 := by
  have h₁ := congrArg Complex.re hh
  have h₂ := congrArg Complex.im hh
  simp only [smul_re,smul_im,smul_eq_mul] at h₁ h₂
  apply mul_right_cancel₀ hd
  unfold det
  linear_combination y.im*h₁-y.re*h₂

theorem rescale {t : ℝ} (hp : General P) (ha : a.Proper P) (hx : x ∈ P)
    (hn : x ∉ a.pts) (hm : y ∉ b.pts)
    (ht : b.b-b.a = t • (a.b-a.a)) (he : a.rays x = b.rays y) :
    y-b.a = t • (x-a.a) := by
  obtain ⟨h₁,h₂,_⟩ := Tri.outside hn
  obtain ⟨h₃,h₄,_⟩ := Tri.outside hm
  have hd := hp.turn_ne hx ha.1 ha.2.1 h₁ h₂ ha.2.2.2.1
  have h : det (x-a.a) (x-a.b) ≠ 0 := by
    convert hd using 2
    simp only [turn,det,sub_im,sub_re]
    ring
  simp only [Tri.rays,Prod.mk.injEq] at he
  obtain ⟨α,_,hα⟩ := factor (sub_ne_zero.mpr h₃) (sub_ne_zero.mpr h₁)
    (by rw [ray_swap y _ h₃,ray_swap x _ h₁];exact he.1.symm)
  obtain ⟨β,_,hβ⟩ := factor (sub_ne_zero.mpr h₄) (sub_ne_zero.mpr h₂)
    (by rw [ray_swap y _ h₄,ray_swap x _ h₂];exact he.2.1.symm)
  have heq : (α-t) • (x-a.a) = (β-t) • (x-a.b) := by
    rw [sub_smul,sub_smul,←hα,←hβ]
    rw [smul_sub] at ht
    simp only [smul_sub]
    linear_combination (norm:=abel) ht
  rwa [←sub_eq_zero.mp (coefficient h heq)]

theorem normalized {s t : ℝ} (hp : General P) (ha : a.Proper P) (hx : x ∈ P)
    (hn : x ∉ a.pts) (hm : y ∉ b.pts)
    (hs : a.b-a.a = s • w) (ht : b.b-b.a = t • w) (hs' : s ≠ 0) (ht' : t ≠ 0)
    (he : a.rays x = b.rays y) :
    s⁻¹ • (x-a.a) = t⁻¹ • (y-b.a) := by
  have h : b.b-b.a = (t/s) • (a.b-a.a) := by rw [ht,hs,smul_smul,div_mul_cancel₀ _ hs']
  rw [rescale hp ha hx hn hm h he,smul_smul,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ ht',one_mul]

end Observers

end Directions
