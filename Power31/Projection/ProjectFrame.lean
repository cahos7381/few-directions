/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectBasic

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

variable {ι : Type*} {S : Finset ι} {V : Submodule ℝ (ι → ℝ)}
  {x y h u v : ι → ℝ} {a b c d e f : ι}

structure Tetra (S : Finset ι) (V : Submodule ℝ (ι → ℝ)) (x y : ι → ℝ)
    (a b c d : ι) where
  A : ι → ℝ
  B : ι → ℝ
  C : ι → ℝ
  D : ι → ℝ
  ma : a ∈ S
  mb : b ∈ S
  mc : c ∈ S
  md : d ∈ S
  va : Mark V A b c d a
  vb : Mark V B a c d b
  vc : Mark V C a b d c
  vd : Mark V D a b c d
  total : ∀ z, A z+B z+C z+D z = 1
  first : ∀ z, A z*x a+B z*x b+C z*x c+D z*x d = x z
  second : ∀ z, A z*y a+B z*y b+C z*y c+D z*y d = y z

def β (x y : ι → ℝ) (a b c z : ι) := orient x y a z c / orient x y a b c
def γ (x y : ι → ℝ) (a b c z : ι) := orient x y a b z / orient x y a b c
def α (x y : ι → ℝ) (a b c z : ι) := 1-β x y a b c z-γ x y a b c z

theorem Chart.beta_mem (g : Chart S V x y) (a b c : ι) :
    β x y a b c ∈ V :=
  div_mem (sub_mem (right_mem (sub_mem g.first (const_mem g.one _)) _)
    (left_mem (sub_mem g.second (const_mem g.one _)) _)) _

theorem Chart.gamma_mem (g : Chart S V x y) (a b c : ι) :
    γ x y a b c ∈ V :=
  div_mem (sub_mem (left_mem (sub_mem g.second (const_mem g.one _)) _)
    (right_mem (sub_mem g.first (const_mem g.one _)) _)) _

theorem Chart.alpha_mem (g : Chart S V x y) (a b c : ι) :
    α x y a b c ∈ V :=
  sub_mem (sub_mem g.one (g.beta_mem a b c)) (g.gamma_mem a b c)

theorem reconstruct (hn : orient x y a b c ≠ 0) (i : ι) :
    (α x y a b c i*x a+β x y a b c i*x b+γ x y a b c i*x c = x i) ∧
    (α x y a b c i*y a+β x y a b c i*y b+γ x y a b c i*y c = y i) := by
  unfold α β γ
  constructor <;> field_simp <;> unfold orient <;> ring

theorem interpolate (x y h : ι → ℝ) (a b c : ι) :
    ∃ r s t : ℝ, ∀ z, α x y a b c z*h a+β x y a b c z*h b+γ x y a b c z*h c =
      r*x z+s*y z+t := by
  let q := orient x y a b c
  let r := ((y c-y a)*(h b-h a)-(y b-y a)*(h c-h a))/q
  let s := ((x b-x a)*(h c-h a)-(x c-x a)*(h b-h a))/q
  refine ⟨r,s,h a-r*x a-s*y a,?_⟩
  intro z
  unfold r s q α β γ orient
  ring

theorem Chart.exists_tetra (g : Chart S V x y) (hn : 3 ≤ S.card)
    (hu : ¬Flat S V x y) : ∃ a b c d, Nonempty (Tetra S V x y a b c d) := by
  unfold Flat at hu
  push Not at hu
  obtain ⟨h,hh,hbad⟩ := hu
  obtain ⟨a,ha,b,hb,c,hc,h₁,h₂,h₃⟩ := two_lt_card.mp hn
  have h₀ := g.good _ ha _ hb _ hc h₁ h₂ h₃
  let l (z : ι) := α x y a b c z*h a+β x y a b c z*h b+γ x y a b c z*h c
  have hl : l ∈ V := add_mem (add_mem (right_mem (g.alpha_mem a b c) _)
    (right_mem (g.beta_mem a b c) _)) (right_mem (g.gamma_mem a b c) _)
  obtain ⟨r,s,t,h₄⟩ := interpolate x y h a b c
  obtain ⟨d,hd,h₅⟩ := hbad r s t
  have hd' : h d-l d ≠ 0 := sub_ne_zero.mpr (fun hz => h₅ (hz.trans (h₄ d)))
  let D (z : ι) := (h z-l z)/(h d-l d)
  let A (z : ι) := α x y a b c z - D z*α x y a b c d
  let B (z : ι) := β x y a b c z - D z*β x y a b c d
  let C (z : ι) := γ x y a b c z - D z*γ x y a b c d
  have hD : D ∈ V := div_mem (sub_mem hh hl) _
  have hA : A ∈ V := sub_mem (g.alpha_mem a b c) (right_mem hD _)
  have hB : B ∈ V := sub_mem (g.beta_mem a b c) (right_mem hD _)
  have hC : C ∈ V := sub_mem (g.gamma_mem a b c) (right_mem hD _)
  have hb₁ : β x y a b c a = 0 := by simp [β,orient]
  have hb₂ : β x y a b c b = 1 := div_self h₀
  have hb₃ : β x y a b c c = 0 := by simp [β,orient]
  have hc₁ : γ x y a b c a = 0 := by simp [γ,orient]
  have hc₂ : γ x y a b c b = 0 := by simp [γ,orient]
  have hc₃ : γ x y a b c c = 1 := div_self h₀
  have hd₁ : D a = 0 := by simp [D,l,α,hb₁,hc₁]
  have hd₂ : D b = 0 := by simp [D,l,α,hb₂,hc₂]
  have hd₃ : D c = 0 := by simp [D,l,α,hb₃,hc₃]
  have hd₄ : D d = 1 := div_self hd'
  refine ⟨a,b,c,d,⟨⟨A,B,C,D,ha,hb,hc,hd,⟨hA,?_⟩,⟨hB,?_⟩,⟨hC,?_⟩,
    ⟨hD,hd₁,hd₂,hd₃,hd₄⟩,?_,?_,?_⟩⟩⟩
  · simp [A,α,hd₁,hd₂,hd₃,hd₄,hb₁,hb₂,hb₃,hc₁,hc₂,hc₃]
  · simp [B,hd₁,hd₂,hd₃,hd₄,hb₁,hb₂,hb₃]
  · simp [C,hd₁,hd₂,hd₃,hd₄,hc₁,hc₂,hc₃]
  · intro z
    unfold A B C α
    ring
  · intro z
    unfold A B C
    linear_combination (reconstruct h₀ z).1 - D z*(reconstruct h₀ d).1
  intro z
  unfold A B C
  linear_combination (reconstruct h₀ z).2 - D z*(reconstruct h₀ d).2

end Directions.BandGap.Lift.AffineConic
