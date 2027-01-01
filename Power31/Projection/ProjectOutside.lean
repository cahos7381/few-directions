/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectFrame

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

variable {ι : Type*} {S : Finset ι} {V : Submodule ℝ (ι → ℝ)}
  {x y h u v : ι → ℝ} {a b c d e f : ι}

theorem Mark.ne (m : Mark V h a b c d) : a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := m
  exact ⟨fun h => zero_ne_one (h₁.symm.trans ((congrArg _ h).trans h₄)),
    fun h => zero_ne_one (h₂.symm.trans ((congrArg _ h).trans h₄)),
    fun h => zero_ne_one (h₃.symm.trans ((congrArg _ h).trans h₄))⟩

theorem Good.no_pair (g : Good S x y) (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    {r s : ℝ} (hrs : r+s=1) (hx : r*x a+s*x b=x e) (hy : r*y a+s*y b=y e) : False := by
  apply g a ha b hb e he hab hea.symm heb.symm
  unfold orient
  rw [←hx,←hy,show r=1-s by linarith]
  ring

namespace Tetra

variable (t : Tetra S V x y a b c d)

def rotate : Tetra S V x y b c d a where
  A := t.B
  B := t.C
  C := t.D
  D := t.A
  ma := t.mb
  mb := t.mc
  mc := t.md
  md := t.ma
  va := by have h := t.vb; unfold Mark at *; tauto
  vb := by have h := t.vc; unfold Mark at *; tauto
  vc := by have h := t.vd; unfold Mark at *; tauto
  vd := t.va
  total z := by linear_combination t.total z
  first z := by linear_combination t.first z
  second z := by linear_combination t.second z

def spin : Tetra S V x y b c a d where
  A := t.B
  B := t.C
  C := t.A
  D := t.D
  ma := t.mb
  mb := t.mc
  mc := t.ma
  md := t.md
  va := by have h := t.vb; unfold Mark at *; tauto
  vb := by have h := t.vc; unfold Mark at *; tauto
  vc := t.va
  vd := by have h := t.vd; unfold Mark at *; tauto
  total z := by linear_combination t.total z
  first z := by linear_combination t.first z
  second z := by linear_combination t.second z

theorem support (g : Chart S V x y) (he : Outer S a b c d e) :
    (t.A e = 0 → t.B e ≠ 0 ∧ t.C e ≠ 0 ∧ t.D e ≠ 0) ∧
    (t.B e = 0 → t.C e ≠ 0 ∧ t.D e ≠ 0) ∧
    (t.C e = 0 → t.D e ≠ 0) := by
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := he
  have h := t.total e
  have hx := t.first e
  have hy := t.second e
  refine ⟨fun hA => ⟨fun hB => ?_,fun hC => ?_,fun hD => ?_⟩,
    (fun hB => ⟨fun hC => ?_,fun hD => ?_⟩),fun hC hD => ?_⟩
  · apply g.good.no_pair t.mc t.md he t.vd.ne.2.2 h₃ h₄ (r:=t.C e) (s:=t.D e)
    all_goals simp_all only [zero_mul,zero_add,add_zero]
  · apply g.good.no_pair t.mb t.md he t.vd.ne.2.1 h₂ h₄ (r:=t.B e) (s:=t.D e)
    all_goals simp_all only [zero_mul,zero_add,add_zero]
  · apply g.good.no_pair t.mb t.mc he t.vc.ne.2.1 h₂ h₃ (r:=t.B e) (s:=t.C e)
    all_goals simp_all only [zero_mul,zero_add,add_zero]
  · apply g.good.no_pair t.ma t.md he t.vd.ne.1 h₁ h₄ (r:=t.A e) (s:=t.D e)
    all_goals simp_all only [zero_mul,add_zero]
  · apply g.good.no_pair t.ma t.mc he t.vc.ne.1 h₁ h₃ (r:=t.A e) (s:=t.C e)
    all_goals simp_all only [zero_mul,add_zero]
  apply g.good.no_pair t.ma t.mb he t.vb.ne.1 h₁ h₂ (r:=t.A e) (s:=t.B e)
  all_goals simp_all only [zero_mul,add_zero]

def Exceptional (r : ℝ) := r ≠ 0 ∧ r ≠ 1

theorem atypical (g : Chart S V x y) (he : Outer S a b c d e) :
    Exceptional (t.A e) ∨ Exceptional (t.B e) ∨ Exceptional (t.C e) ∨ Exceptional (t.D e) := by
  obtain ⟨ha,hb,hc⟩ := t.support g he
  have h := t.total e
  unfold Exceptional
  by_contra! hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  by_cases hA : t.A e = 0
  · obtain ⟨hB,hC,hD⟩ := ha hA
    linarith [h₂ hB,h₃ hC,h₄ hD]
  have hA' := h₁ hA
  by_cases hB : t.B e = 0
  · obtain ⟨hC,hD⟩ := hb hB
    linarith [h₃ hC,h₄ hD]
  have hB' := h₂ hB
  by_cases hC : t.C e = 0
  · linarith [h₄ (hc hC)]
  have hC' := h₃ hC
  by_cases hD : t.D e = 0
  · linarith
  linarith [h₄ hD]

theorem shared (g : Chart S V x y) (he : Outer S a b c d e) (hf : Outer S a b c d f)
    (hne : e ≠ f) :
    (t.A e ≠ 0 → t.A f ≠ 0 → t.A e = 1 ∧ t.A f = 1) ∧
    (t.B e ≠ 0 → t.B f ≠ 0 → t.B e = 1 ∧ t.B f = 1) ∧
    (t.C e ≠ 0 → t.C f ≠ 0 → t.C e = 1 ∧ t.C f = 1) ∧
    (t.D e ≠ 0 → t.D f ≠ 0 → t.D e = 1 ∧ t.D f = 1) := by
  refine ⟨g.level t.mb t.mc t.md t.ma t.vc.ne.2.1 t.vd.ne.2.1 t.vd.ne.2.2 t.va
      ?_ ?_ hne, g.level t.ma t.mc t.md t.mb t.vc.ne.1 t.vd.ne.1 t.vd.ne.2.2 t.vb ?_ ?_ hne,
    g.level t.ma t.mb t.md t.mc t.vb.ne.1 t.vd.ne.1 t.vd.ne.2.1 t.vc ?_ ?_ hne,
    g.level t.ma t.mb t.mc t.md t.vb.ne.1 t.vc.ne.1 t.vc.ne.2.1 t.vd he hf hne⟩
  all_goals unfold Outer at *; tauto

end Tetra

end Directions.BandGap.Lift.AffineConic
