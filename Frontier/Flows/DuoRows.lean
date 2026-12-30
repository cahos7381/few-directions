/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoCollinear

/-!
# Conic and parallel alternatives for records with arbitrary distinct anchors
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Duo

open Complex Corners Grid Views Views.Spread Dilations Observers

variable {X Y U : Finset ℂ} {a b x y z w : ℂ} {f g : ℂ → ℂ}
  {E F : Finset (ℂ × ℂ)} {K B T : ℕ}

def triple (f g : ℂ → ℂ) (x : ℂ) : Tri := ⟨x,f x,g x⟩

def word (f g : ℂ → ℂ) (e : ℂ × ℂ) := (triple f g e.1).rays e.2

def base (f : ℂ → ℂ) (x : ℂ) := code (f x-x)

def fixed (E : Finset (ℂ × ℂ)) (f : ℂ → ℂ) (d : ℂ) :=
  E.filter fun p => base f p.1=d

def coincide (E : Finset (ℂ × ℂ)) (f g : ℂ → ℂ) (x z : ℂ) :=
  (E.image Prod.snd).filter fun y =>
    (x,y) ∈ E ∧ ∃ w, (z,w) ∈ E ∧ word f g (x,y) = word f g (z,w)

structure Sample (E : Finset (ℂ × ℂ)) (f g : ℂ → ℂ) : Prop where
  distinct : ∀ ⦃x y⦄, (x,y) ∈ E → x ≠ f x ∧ x ≠ g x ∧ f x ≠ g x
  sees : ∀ ⦃x y⦄, (x,y) ∈ E → turn x (f x) y ≠ 0
  legal : ∀ ⦃x y⦄, (x,y) ∈ E → y ∉ (triple f g x).pts

theorem Sample.restrict (h : Sample E f g) (hs : F ⊆ E) : Sample F f g :=
  ⟨fun _ _ he => h.distinct (hs he),fun _ _ he => h.sees (hs he),
    fun _ _ he => h.legal (hs he)⟩

theorem Sample.unique (h : Sample E f g) (hy : (x,y) ∈ E) (hw : (x,w) ∈ E)
    (he : word f g (x,y) = word f g (x,w)) : y=w := by
  have hh := CapSample.base_scale (t:=1) (a:=triple f g x) (b:=triple f g x)
    (h.sees hy) (h.legal hy) (h.legal hw) (by rw [one_smul]) he
  rw [one_smul] at hh
  exact (sub_left_inj.mp hh).symm

theorem Sample.view_eq (h : Sample E f g) (hy : (x,y) ∈ E) (hw : (z,w) ∈ E)
    (hb : base f x = base f z) (he : word f g (x,y) = word f g (z,w)) :
    view (Sift.signed f) (x,y) = view (Sift.signed f) (z,w) := by
  have h₁ := (h.distinct hy).1.symm
  have h₂ := (h.distinct hw).1.symm
  obtain ⟨t,ht,hc⟩ := factor (sub_ne_zero.mpr h₂) (sub_ne_zero.mpr h₁)
    ((det_iff_ray h₂ h₁).mp ((code_eq_iff_det
      (sub_ne_zero.mpr h₂) (sub_ne_zero.mpr h₁)).mp hb.symm))
  exact (Sift.view_equal ht h₁ (CapSample.base_scale
    (a:=triple f g x) (b:=triple f g z) (h.sees hy) (h.legal hy) (h.legal hw) hc he) hc).symm

theorem Sample.dictionary (h : Sample E f g) (d : ℂ) :
    ((fixed E f d).image (view (Sift.signed f))).card ≤ (E.image (word f g)).card := by
  apply Sift.codebook (fun e q => word f g e=q)
  · exact fun e he => ⟨_,mem_image_of_mem _ (mem_filter.mp he).1,rfl⟩
  rintro ⟨x,y⟩ he ⟨z,w⟩ hh i _ ha hb
  obtain ⟨he,he'⟩ := mem_filter.mp he
  obtain ⟨hh,hh'⟩ := mem_filter.mp hh
  exact h.view_eq he hh (he'.trans hh'.symm) (ha.trans hb.symm)

theorem coincide_sub (hs : E ⊆ X ×ˢ Y) :
    coincide E f g x z ⊆ Y := fun _ h => (mem_product.mp (hs (mem_filter.mp h).2.1)).2

theorem Sample.skew (h : Sample E f g) (hne : base f x ≠ base f z)
    (hn : (coincide E f g x z).Nonempty) :
    (∃ y, (x,y) ∈ E) ∧ (Collinear ℝ (↑(coincide E f g x z) : Set ℂ) ∨
      OnConic (insert x (coincide E f g x z))) := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨_,hx,w,hz,_⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂,h₃⟩ := h.distinct hx
  have hd : det (f x-x) (f z-z) ≠ 0 := fun hh => hne
    ((code_eq_iff_det (sub_ne_zero.mpr h₁.symm) (sub_ne_zero.mpr (h.distinct hz).1.symm)).mpr hh)
  have hm : ∀ y ∈ coincide E f g x z, ∃ w, Matches x (f x) (g x) z (f z) (g z) y w := by
    intro u hu
    obtain ⟨_,h₁,v,h₂,hw⟩ := mem_filter.mp hu
    exact ⟨v,matched (a:=triple f g x) (b:=triple f g z) (h.legal h₁) (h.legal h₂) hw⟩
  refine ⟨⟨y,hx⟩,?_⟩
  by_cases he : turn x (f x) (g x)=0
  · exact Or.inl (line_of_matches h₁ h₂ h₃ he hd hm)
  obtain ⟨a,b,c,d,e,h',h₀,hh⟩ := through_three he hd hm
  exact Or.inr ⟨a,b,c,d,e,h',h₀,fun _ hq => hh _ (insert_subset_insert _
    (subset_insert _ _ |>.trans (subset_insert _ _)) hq)⟩

end Directions.BandGap.Lift.Duo
