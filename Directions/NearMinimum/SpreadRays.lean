module

public import Directions.NearMinimum.SpreadFamily

/-!
# Ordered triples of real one-dimensional subspaces
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}
    {F₀ : PlaneMap} {Z : Finset (Submodule ℝ ℂ)}

abbrev Direction := Submodule ℝ ℂ

def Tri.rays (d : Tri) (p : ℂ) : Direction × Direction × Direction :=
  (ray (d.a-p),ray (d.b-p),ray (d.c-p))

def observations (I : Finset ℕ) (d : ℕ → Tri) (V : ℕ → Finset ℂ) :=
  I.biUnion fun i => (V i).image (d i).rays

def Legal (I : Finset ℕ) (d : ℕ → Tri) (V : ℕ → Finset ℂ) :=
  ∀ i ∈ I, ∀ p ∈ V i, p ∉ (d i).pts

def Uses (I : Finset ℕ) (d : ℕ → Tri) (V : ℕ → Finset ℂ) (Z : Finset Direction) :=
  ∀ i ∈ I, ∀ p ∈ V i, ∀ x ∈ (d i).pts, ray (x-p) ∈ Z

def contained (I : Finset ℕ) (d : ℕ → Tri) (X : Finset ℂ) :=
  I.filter fun i => (d i).pts ⊆ X

def onTrace (I : Finset ℕ) (d : ℕ → Tri) (V : ℕ → Finset ℂ) (X : Finset ℂ) :=
  ∑ i ∈ contained I d X, (V i ∩ X).card

def moved (F : PlaneMap) (V : ℕ → Finset ℂ) (i : ℕ) := (V i).image F

/-- Slope in the new chart, as a function of an unoriented direction. -/
def asSlope (F : PlaneMap) (L : Direction) := Classical.epsilon (fun s : ℝ =>
  ∀ x y : ℂ, x ≠ y → ray (x-y) = L → slope (F y) (F x) = s)

theorem asSlope_ray (F : PlaneMap) (hne : x ≠ y) :
    asSlope F (ray (x-y)) = slope (F y) (F x) := by
  have hh : ∃ s : ℝ, ∀ u v : ℂ, u ≠ v → ray (u-v) = ray (x-y) → slope (F v) (F u) = s := by
    refine ⟨slope (F y) (F x),?_⟩
    intro u v h he
    exact congrArg chart ((code_affine_iff F h hne).mpr ((ray_eq_iff
      (sub_ne_zero.mpr h) (sub_ne_zero.mpr hne)).mp he))
  exact (Classical.epsilon_spec hh x y hne rfl).symm

theorem moved_mass (F : PlaneMap) (I : Finset ℕ) (V : ℕ → Finset ℂ) :
    mass I (moved F V) = mass I V := sum_congr rfl fun _ _ => card_image_of_injective _ F.injective

namespace Diagram

variable {a : Diagram (P.image F₀) I}
    (hd : a.d = fun i => (d₁ i).move F₀)
include hd

theorem moved_clean (ho : O ⊆ P) (hs : ∀ i ∈ I, V i ⊆ O) (hu : Legal I d₁ V) :
    a.Clean (moved F₀ V) := by
  intro i hi p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rw [hd,Tri.move_pts]
  exact ⟨mem_image_of_mem _ (ho (hs i hi hx)),fun h => hu i hi _ hx
    (by obtain ⟨y,hy,he⟩ := mem_image.mp h; exact F₀.injective he ▸ hy)⟩

theorem moved_uses (hu : Legal I d₁ V) (hz : Uses I d₁ V Z) :
    ∀ i ∈ I, ∀ p ∈ moved F₀ V i, ∀ x ∈ (a.d i).pts, slope p x ∈ Z.image (asSlope F₀) := by
  intro i hi p hp x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  rw [hd,Tri.move_pts] at hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,hz i hi _ hy _ hx',asSlope_ray F₀ (fun he => hu _ hi _ hy (he ▸ hx'))⟩

theorem moved_records (hu : Legal I d₁ V) :
    (a.spectrum (moved F₀ V)).card ≤ (observations I d₁ V).card := by
  let f := fun t : Direction × Direction × Direction =>
    (asSlope F₀ t.1,asSlope F₀ t.2.1,asSlope F₀ t.2.2)
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro t ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside (hu i hi x hx)
  refine mem_image.mpr ⟨(d₁ i).rays x,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hx⟩,?_⟩
  simp only [f,Tri.rays,asSlope_ray F₀ h₁.symm,asSlope_ray F₀ h₂.symm,asSlope_ray F₀ h₃.symm,
    hd,Tri.move,Tri.slopes]

end Diagram

end Spread

end Views

end Directions
