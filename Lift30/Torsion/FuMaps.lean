/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuOrbits

/-!
# Projectivities acting on a normalized maximal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

variable {x y z : ℂ} {f g : ℂ → ℂ}

/-- A projectivity acting on a finite subset of the affine chart. -/
structure Action (A : Finset ℂ) (f : ℂ → ℂ) : Prop where
  closed : ∀ x ∈ A, f x ∈ A
  graph : ∃ F : Form, F.Proper ∧ ∀ x ∈ A, F.Holds x (f x)

theorem Action.inj (a : Action A f) : Set.InjOn f ↑A := by
  obtain ⟨F,hf,he⟩ := a.graph
  intro x hx y hy h
  exact hf.inject (he x hx) (by rw [h]; exact he y hy)

def compose (G F : Form) : Form :=
  ⟨G.a*F.c+G.b*F.a,G.a*F.d+G.b*F.b,G.c*F.c+G.d*F.a,G.c*F.d+G.d*F.b⟩

theorem compose_proper {G : Form} (hf : F.Proper) (hg : G.Proper) :
    (compose G F).Proper := by
  intro h
  apply mul_ne_zero (sub_ne_zero.mpr hf) (sub_ne_zero.mpr hg)
  simp only [compose] at h
  linear_combination -h

theorem compose_holds {G : Form} (ha : F.Holds x y) (hb : G.Holds y z) :
    (compose G F).Holds x z := by
  simp only [compose, Form.Holds] at ha hb ⊢
  linear_combination (F.a*x+F.b)*hb - (G.a*z-G.c)*ha

theorem Action.comp (b : Action A g) (a : Action A f) : Action A (g ∘ f) := by
  obtain ⟨F,hf,he⟩ := a.graph
  obtain ⟨G,hg,hv⟩ := b.graph
  exact ⟨fun _ h => b.closed _ (a.closed _ h),_,compose_proper hf hg,
    fun _ h => compose_holds (he _ h) (hv _ (a.closed _ h))⟩

theorem model_rigid (hw : IsPrimitiveRoot w 60)
    (hr : ∀ x ∈ model w i, u*x ∈ model w i) : u = 1 := by
  have hu := hr 1 (model_one w i)
  have hv := hr (-1) (model_neg_one hw i)
  rw [mul_one] at hu
  rw [mul_neg_one] at hv
  rcases model_axis hw hu hv with e|rfl
  · exact e
  have h : ∃ k ∈ labels i, (30+k)%60 ∉ labels i := by fin_cases i <;> decide
  obtain ⟨k,hk,hk'⟩ := h
  apply (hk' _).elim
  rw [← model_mem hw (Nat.mod_lt _ (by decide)),phase_power hw,pow_add,phase_half hw]
  exact hr _ (mem_image_of_mem _ hk)

theorem monomial_action (hw : IsPrimitiveRoot w 60) (a : Action (model w i) f)
    (hf : F.Proper) (hm : ¬ F.Mixed) (he : ∀ x ∈ model w i, F.Holds x (f x)) :
    (∀ x ∈ model w i, f x = x) ∨ (∀ x ∈ model w i, f x = x⁻¹) := by
  have hn (x) (hx : x ∈ model w i) := unit_ne (roots_unit (by decide) (model_roots hw i hx))
  unfold Form.Mixed at hm
  push Not at hm
  by_cases h : F.a ≠ 0 ∨ F.d ≠ 0
  · obtain ⟨hb,hc⟩ := hm h
    have hd : F.a*F.d ≠ 0 := by simpa [Form.Proper,hb] using hf
    have ha := left_ne_zero_of_mul hd
    have h₁ (x) (hx : x ∈ model w i) : f x = F.d/F.a * x⁻¹ := by
      have h' := he _ hx
      rw [Form.Holds,hb,hc,add_zero,zero_mul,zero_add] at h'
      rw [← h']
      field_simp [hn _ hx]
    have h₂ : F.d/F.a = 1 := by
      apply model_rigid (i := i) hw
      intro x hx
      have h₃ := a.closed _ (model_inv hw hx)
      rwa [h₁ _ (model_inv hw hx),inv_inv] at h₃
    exact Or.inr (fun x hx => by rw [h₁ x hx,h₂,one_mul])
  push Not at h
  have hb : F.b ≠ 0 := hf.top.resolve_left (not_not.mpr h.1)
  have h₁ (x) (hx : x ∈ model w i) : f x = F.c/F.b * x := by
    have h' := he _ hx
    rw [Form.Holds,h.1,h.2,zero_mul,zero_add,add_zero] at h'
    rw [div_mul_eq_mul_div,← h',mul_div_cancel_left₀ _ hb]
  have h₂ : F.c/F.b = 1 := by
    apply model_rigid (i := i) hw
    intro x hx
    rw [← h₁ _ hx]
    exact a.closed _ hx
  exact Or.inl (fun x hx => by rw [h₁ x hx,h₂,one_mul])

theorem action_sample (hw : IsPrimitiveRoot w 60) (a : Action (model w i) f)
    (hf : F.Proper) (hm : F.Mixed) (he : ∀ x ∈ model w i, F.Holds x (f x)) :
    Sample (model w i) id f 60 F :=
  ⟨Function.injective_id.injOn,a.inj,fun _ hx => model_roots hw i hx,
    fun _ hx => model_roots hw i (a.closed _ hx),hf,hm,he⟩

theorem mixed_symmetry (hw : IsPrimitiveRoot w 60)
    (a : Action (model w i) f) (d : Sample (model w i) id f 60 F) :
    ∀ x ∈ model w i, F.Holds (f x) x := by
  have hh : 0 < 60 := by decide
  have hd := d.domain hh (model_card hw i)
  rw [image_id] at hd
  obtain ⟨u,v,p,g⟩ := align d hh (model_card hw i)
  have hu := unit_ne (roots_unit hh g.first)
  have hv := unit_ne (roots_unit hh g.second)
  have ht (x) (hx : x ∈ model w i) : Through p (v*f x) (u*x) :=
    through_exchange ((g.relation x _).mp (d.holds x hx))
  have hi (x) (hx : x ∈ model w i) : F.Holds (u⁻¹*(v*f x)) (v⁻¹*(u*x)) := by
    rw [g.relation,mul_inv_cancel_left₀ hu,mul_inv_cancel_left₀ hv]
    exact ht x hx
  have he : v⁻¹*u = 1 := by
    apply model_rigid (i := i) hw
    intro x hx
    have hy : u⁻¹*(v*f x) ∈ model w i := by
      rw [hd]
      exact mem_filter.mpr ⟨mul_mem_roots hh (inv_root hh g.first)
        (mul_mem_roots hh g.second (d.hy x hx)),_,mul_mem_roots hh (inv_root hh g.second)
          (mul_mem_roots hh g.first (d.hx x hx)),hi x hx⟩
    have H := d.proper.unique (hi x hx) (d.holds _ hy)
    rw [mul_assoc,H]
    exact a.closed _ hy
  have h : u = v := by
    apply mul_left_cancel₀ (inv_ne_zero hv)
    rw [he,inv_mul_cancel₀ hv]
  intro x hx
  rw [g.relation,h]
  simpa only [h] using ht x hx

end Directions.BandGap.Lift.Fu
