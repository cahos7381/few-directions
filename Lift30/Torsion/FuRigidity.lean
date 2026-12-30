/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuWords

/-!
# Ordinary projective rigidity at fourteen points
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Ordinary projective equivalence over the complex numbers.
The determinant condition makes the displayed inclusion injective. -/
def Projective (A B : Finset ℂ) : Prop :=
  A.card = B.card ∧ ∃ F : Form, F.Proper ∧ ∀ x ∈ A, ∃ y ∈ B, F.Holds x y

/-- On sets of roots, this is rotation by a root of unity. -/
def Rotated (A B : Finset ℂ) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ A.image (u * ·) = B

theorem Rotated.projective (a : Rotated A B) : Projective A B := by
  obtain ⟨u,hu,rfl⟩ := a
  refine ⟨(card_image_of_injective _ (mul_right_injective₀ hu)).symm,⟨0,1,u,0⟩,
    by simp [Form.Proper,Ne.symm hu],?_⟩
  exact fun x hx => ⟨u*x,mem_image_of_mem _ hx,by simp [Form.Holds]⟩

theorem Rotated.symm (a : Rotated A B) : Rotated B A := by
  obtain ⟨u,hu,rfl⟩ := a
  refine ⟨u⁻¹,inv_ne_zero hu,?_⟩
  simp [image_image, inv_mul_cancel₀ hu]

theorem Rotated.trans (a : Rotated A B) (b : Rotated B C) : Rotated A C := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨v*u,mul_ne_zero hv hu,by simp [image_image,mul_assoc]⟩

theorem Rotated.follow (a : Rotated A B) (b : Projective B C) : Projective A C := by
  obtain ⟨hc,F,hf,he⟩ := b
  refine ⟨a.projective.1.trans hc,?_⟩
  obtain ⟨u,hu,rfl⟩ := a
  refine ⟨F.scale u 1,scale_proper hf hu one_ne_zero,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := he (u*x) (mem_image_of_mem _ hx)
  exact ⟨y,hy,by rwa [Form.scale_iff,one_mul]⟩

theorem Rotated.of_inclusion (hu : u ≠ 0) (he : A.card = B.card)
    (hs : ∀ x ∈ A, u*x ∈ B) : Rotated A B :=
  ⟨u,hu,eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    (by rw [card_image_of_injective _ (mul_right_injective₀ hu),he])⟩

theorem inv_root (hh : 0 < h) (hu : u ∈ roots h) : u⁻¹ ∈ roots h := by
  rw [mem_roots hh, inv_pow, (mem_roots hh).mp hu, inv_one]

/-- In the non-monomial case the partner involution exchanges the
input and output sets once they have been rotated into place. -/
theorem mixed_rotation (hh : 0 < h) (ha : A ⊆ roots h) (hb : B ⊆ roots h)
    (hc : A.card = 14) (he : A.card = B.card)
    (hf : F.Proper) (hm : F.Mixed) (hg : ∀ x ∈ A, ∃ y ∈ B, F.Holds x y) :
    Rotated A B := by
  have hd : A = dom F h := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := hg x hx
      exact mem_filter.mpr ⟨ha hx,y,hb hy,hxy⟩
    rw [hc]
    exact fourteen (graph_sample hf hm) hh
  obtain ⟨u,v,p,g⟩ := align (graph_sample (h := h) hf hm) hh (hd ▸ hc)
  have hu := unit_ne (roots_unit hh g.first)
  have hv := unit_ne (roots_unit hh g.second)
  apply Rotated.of_inclusion (mul_ne_zero (inv_ne_zero hv) hu) he
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hg _ hx
  have ht : Through p (v*y) (u*x) := by
    rw [Through, mul_comm (v*y) (u*x),add_comm (v*y)]
    exact (g.relation _ _).mp hxy
  have hq : F.Holds (u⁻¹*(v*y)) (v⁻¹*(u*x)) := by
    rw [g.relation,mul_inv_cancel_left₀ hu,mul_inv_cancel_left₀ hv]
    exact ht
  have hx' : u⁻¹*(v*y) ∈ A := by
    rw [hd]
    exact mem_filter.mpr ⟨mul_mem_roots hh (inv_root hh g.first)
      (mul_mem_roots hh g.second (hb hy)),_,mul_mem_roots hh (inv_root hh g.second)
        (mul_mem_roots hh g.first (ha hx)),hq⟩
  obtain ⟨z,hz,hz'⟩ := hg _ hx'
  rw [mul_assoc,hf.unique hq hz']
  exact hz

theorem monomial_rotation (ha : ∀ x ∈ A, x ≠ 0) (hi : ∀ x ∈ A, x⁻¹ ∈ A)
    (he : A.card = B.card) (hf : F.Proper) (hm : ¬ F.Mixed)
    (hg : ∀ x ∈ A, ∃ y ∈ B, F.Holds x y) : Rotated A B := by
  unfold Form.Mixed at hm
  push Not at hm
  by_cases h : F.a ≠ 0 ∨ F.d ≠ 0
  · obtain ⟨hb,hc⟩ := hm h
    have hd : F.a*F.d ≠ 0 := by simpa [Form.Proper,hb] using hf
    have h₁ := left_ne_zero_of_mul hd
    have h₂ := right_ne_zero_of_mul hd
    apply Rotated.of_inclusion (div_ne_zero h₂ h₁) he
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hg _ (hi _ hx)
    rw [Form.Holds,hb,hc,add_zero,zero_mul,zero_add] at hy'
    have e : F.d / F.a * x = y := by
      rw [← hy']
      field_simp [ha x hx]
    rwa [e]
  push Not at h
  have hd : F.b*F.c ≠ 0 := by
    intro h'
    exact hf (by rw [h.1,h',zero_mul])
  have h₁ := left_ne_zero_of_mul hd
  have h₂ := right_ne_zero_of_mul hd
  apply Rotated.of_inclusion (div_ne_zero h₂ h₁) he
  intro x hx
  obtain ⟨y,hy,hy'⟩ := hg _ hx
  rw [Form.Holds,h.1,h.2,zero_mul,zero_add,add_zero] at hy'
  have e : F.c / F.b * x = y := by rw [div_mul_eq_mul_div,← hy',mul_div_cancel_left₀ _ h₁]
  rwa [e]

theorem rotation_unique (hw : IsPrimitiveRoot w 60)
    (h : Rotated (model w i) (model w j)) : i = j := by
  obtain ⟨u,_,he⟩ := h
  have hi (x) (hx : x ∈ model w i) : u*x ∈ model w j := he ▸ mem_image_of_mem _ hx
  have hu := hi 1 (model_one w i)
  have hv := hi (-1) (model_neg_one hw i)
  rw [mul_one] at hu
  rw [mul_neg_one] at hv
  by_contra hn
  obtain ⟨⟨k,hk,hk'⟩,⟨l,hl,hl'⟩⟩ := labels_distinct hn
  rcases model_axis hw hu hv with rfl|rfl
  · apply hk'
    rw [← model_mem hw (labels_range i k hk)]
    simpa only [one_mul] using hi _ (mem_image_of_mem _ hk)
  apply hl'
  rw [← model_mem hw (Nat.mod_lt _ (by decide)),phase_power hw,pow_add,phase_half hw]
  exact hi _ (mem_image_of_mem _ hl)

/-- Changing the primitive root in the second family can change the
ordinary complex projective equivalence class. -/
theorem projective_iff (hw : IsPrimitiveRoot w 60) :
    Projective (model w i) (model w j) ↔ i = j := by
  constructor
  · rintro ⟨he,F,hf,hg⟩
    apply rotation_unique hw
    by_cases hm : F.Mixed
    · exact mixed_rotation (by decide) (model_roots hw i) (model_roots hw j)
        (model_card hw i) he hf hm hg
    exact monomial_rotation (fun _ hx => unit_ne (roots_unit (by decide) (model_roots hw i hx)))
      (fun _ hx => model_inv hw hx) he hf hm hg
  rintro rfl
  exact Rotated.projective ⟨1,one_ne_zero,by simp⟩

end Directions.BandGap.Lift.Fu
