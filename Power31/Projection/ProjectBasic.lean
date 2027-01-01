/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapConic

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

/-!
# Six-point exceptions in general affine projections

The index set carries a space V of allowed real coordinate functions containing
the constants. If every two coordinates give a co-conic picture and one picture
is in general position, an excess of affine dimension forces six points with
three common midpoints. The statements also apply when the points are indexed
by themselves and V consists of all real affine forms on the ambient space.
-/

variable {ι : Type*} {S : Finset ι} {V : Submodule ℝ (ι → ℝ)}
  {x y h u v : ι → ℝ} {a b c d e f : ι}

def picture (x y : ι → ℝ) (p : ι) : ℂ := ⟨x p,y p⟩

def orient (x y : ι → ℝ) (a b c : ι) : ℝ :=
  (x b-x a)*(y c-y a) - (x c-x a)*(y b-y a)

def Good (S : Finset ι) (x y : ι → ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → orient x y a b c ≠ 0

structure Chart (S : Finset ι) (V : Submodule ℝ (ι → ℝ)) (x y : ι → ℝ) : Prop where
  one : (1 : ι → ℝ) ∈ V
  first : x ∈ V
  second : y ∈ V
  good : Good S x y
  test : ∀ u ∈ V, ∀ v ∈ V, OnConic (S.image (picture u v))

def Flat (S : Finset ι) (V : Submodule ℝ (ι → ℝ)) (x y : ι → ℝ) : Prop :=
  ∀ h ∈ V, ∃ r s t : ℝ, ∀ z ∈ S, h z = r*x z+s*y z+t

def Paired (S : Finset ι) (V : Submodule ℝ (ι → ℝ)) : Prop :=
  S.card = 6 ∧ ∃ a b c d e f, S = {a,b,c,d,e,f} ∧
    ∀ h ∈ V, h a + h b = h c + h d ∧ h c + h d = h e + h f

def Outer (S : Finset ι) (a b c d e : ι) : Prop :=
  e ∈ S ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d

def Mark (V : Submodule ℝ (ι → ℝ)) (u : ι → ℝ) (a b c d : ι) : Prop :=
  u ∈ V ∧ u a = 0 ∧ u b = 0 ∧ u c = 0 ∧ u d = 1

theorem const_mem (h₁ : (1 : ι → ℝ) ∈ V) (r : ℝ) : (fun _ : ι => r) ∈ V := by
  convert V.smul_mem r h₁ using 1
  ext
  simp

theorem left_mem (hh : h ∈ V) (r : ℝ) : (fun a => r*h a) ∈ V :=
  V.smul_mem r hh

theorem right_mem (hh : h ∈ V) (r : ℝ) : (fun a => h a*r) ∈ V := by
  simpa only [mul_comm] using left_mem hh r

theorem div_mem (hh : h ∈ V) (r : ℝ) : (fun a => h a/r) ∈ V := by
  simpa only [div_eq_mul_inv] using right_mem hh r⁻¹

theorem add_mem (hh : h ∈ V) (hu : u ∈ V) : (fun a => h a+u a) ∈ V :=
  V.add_mem hh hu

theorem sub_mem (hh : h ∈ V) (hu : u ∈ V) : (fun a => h a-u a) ∈ V :=
  V.sub_mem hh hu

theorem cut {a b c : ℝ} (hp : (a:ℝ) ≠ b) (hq : (b:ℝ) ≠ c) (hr : (a:ℝ) ≠ c)
    {r s t : ℝ} (ha : r*a^2+s*a+t = 0) (hb : r*b^2+s*b+t = 0)
    (hc : r*c^2+s*c+t = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
  have h₁ : r*(a+b)+s = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hp)
    linear_combination ha - hb
  have h₂ : r*(b+c)+s = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq)
    linear_combination hb - hc
  have h₃ : r = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hr)
    linear_combination h₁ - h₂
  subst r
  simp only [zero_mul,zero_add] at h₁ ha
  exact ⟨rfl,h₁,by simpa [h₁] using ha⟩

theorem residual (ht : OnConic (S.image (picture u h)))
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hab : u a ≠ u b) (hbc : u b ≠ u c) (hac : u a ≠ u c)
    (ha' : h a = 0) (hb' : h b = 0) (hc' : h c = 0)
    (hd' : h d ≠ 0) (he' : h e ≠ 0) (hf' : h f ≠ 0) :
    orient u h d e f = 0 := by
  obtain ⟨A,B,C,D,E,F,hne,hall⟩ := ht
  have hv (i) (hi : i ∈ S) :
      A*(u i)^2 + B*u i*h i + C*(h i)^2 + D*u i + E*h i + F = 0 :=
    hall (picture u h i) (mem_image_of_mem _ hi)
  obtain ⟨rfl,rfl,rfl⟩ := cut (r:=A) (s:=D) (t:=F) hab hbc hac
    (by simpa [ha'] using hv _ ha) (by simpa [hb'] using hv _ hb)
    (by simpa [hc'] using hv _ hc)
  have hr (i) (hi : i ∈ S) (hn : h i ≠ 0) : B*u i+C*h i+E = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination hv _ hi
  have hr₁ := hr _ hd hd'
  have hr₂ := hr _ he he'
  have hr₃ := hr _ hf hf'
  by_cases ht : B = 0
  · subst B
    have hn : C ≠ 0 := by
      intro hh
      subst C
      simp at hr₁
      simp [hr₁] at hne
    apply mul_left_cancel₀ hn
    unfold orient
    linear_combination (u e-u d)*(hr₃-hr₁) - (u f-u d)*(hr₂-hr₁)
  apply mul_left_cancel₀ ht
  unfold orient
  linear_combination (h f-h d)*(hr₂-hr₁) - (h e-h d)*(hr₃-hr₁)


def shift (x y : ι → ℝ) (t : ℝ) := fun i => x i+t*y i

def bad (x y : ι → ℝ) (a b : ι) := (x a-x b)/(y b-y a)

theorem away {t : ℝ} (h : x a = x b → y a = y b → False)
    (ht : t ≠ bad x y a b) : shift x y t a ≠ shift x y t b := by
  unfold shift
  intro he
  by_cases hh : y a = y b
  · rw [hh] at he
    exact h (add_right_cancel he) hh
  apply ht
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hh))).mpr
  linear_combination -he

theorem Chart.drop (g : Chart S V x y) (hh : h ∈ V)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : h a = 0) (hb' : h b = 0) (hc' : h c = 0)
    (hd' : h d ≠ 0) (he' : h e ≠ 0) (hf' : h f ≠ 0) :
    orient x h d e f = 0 ∧ orient y h d e f = 0 := by
  have hn := g.good _ ha _ hb _ hc hab hac hbc
  let T : Finset ℝ := {bad x y a b,bad x y b c,bad x y a c}
  have hr (t) (ht : t ∉ T) : orient x h d e f+t*orient y h d e f = 0 := by
    simp only [T,mem_insert,mem_singleton,not_or] at ht
    have hu : shift x y t ∈ V := add_mem g.first (left_mem g.second t)
    have hr := residual (g.test _ hu _ hh) ha hb hc hd he hf
      (away (fun hu hv => hn (by simp [orient,hu,hv])) ht.1)
      (away (fun hu hv => hn (by simp [orient,hu,hv])) ht.2.1)
      (away (fun hu hv => hn (by simp [orient,hu,hv])) ht.2.2) ha' hb' hc' hd' he' hf'
    unfold shift orient at hr
    unfold orient
    linear_combination hr
  obtain ⟨s,hs⟩ := Finset.exists_notMem T
  obtain ⟨t,ht⟩ := Finset.exists_notMem (insert s T)
  rw [mem_insert,not_or] at ht
  have hh : orient y h d e f = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht.1)
    linear_combination hr _ ht.2 - hr _ hs
  exact ⟨by simpa [hh] using hr _ hs,hh⟩

theorem Chart.level (g : Chart S V x y)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hm : Mark V h a b c d) (he : Outer S a b c d e) (hf : Outer S a b c d f)
    (hef : e ≠ f) (he' : h e ≠ 0) (hf' : h f ≠ 0) :
    h e = 1 ∧ h f = 1 := by
  obtain ⟨hh,ha',hb',hc',hd'⟩ := hm
  have hn := g.good _ hd _ he.1 _ hf.1 he.2.2.2.2.symm hf.2.2.2.2.symm hef
  obtain ⟨h₁,h₂⟩ := g.drop hh ha hb hc hd he.1 hf.1 hab hac hbc ha' hb' hc'
    (hd'.trans_ne one_ne_zero) he' hf'
  rw [← hd']
  constructor
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ hn
    unfold orient at *
    linear_combination (y e-y d)*h₁ - (x e-x d)*h₂
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hn
  unfold orient at *
  linear_combination (y f-y d)*h₁ - (x f-x d)*h₂

end Directions.BandGap.Lift.AffineConic
