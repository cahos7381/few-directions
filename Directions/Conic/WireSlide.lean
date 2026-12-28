module

public import Directions.Conic.WireWronskian
public import Directions.NearMinimum.DuoProducts
public import Directions.NearMinimum.LinearLocus

/-!
# Transfer parallel chords on a conic through two fixed points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


/-- The group is used only for this chord identity. -/
theorem chord_product (hg : General X) (hx : OnConic X) (hn : 5≤X.card) :
    ∃ (G : Type) (_ : CommGroup G) (f : ℂ → G),
      ∀ x∈X, ∀ y∈X, ∀ a∈X, ∀ b∈X, x≠y → a≠b →
        (code (x-y)=code (a-b) ↔ f x*f y=f a*f b) := by
  obtain ⟨F,J,hf,hr⟩ := LinearBound.standard_form hg hn hx
  have he : ∀ x∈X.image F,J x := by
    intro x hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact hr _ hy
  have hp : ∃ (G : Type) (_ : CommGroup G), Nonempty (Duo.Parameters (X.image F) G) := by
    rcases hf with rfl|rfl|rfl
    · exact ⟨ℂˣ,inferInstance,⟨Duo.circle he⟩⟩
    · exact ⟨Multiplicative ℝ,inferInstance,⟨Duo.para he⟩⟩
    exact ⟨ℝˣ,inferInstance,⟨Duo.hyper he⟩⟩
  obtain ⟨G,gg,⟨h⟩⟩ := hp
  refine ⟨G,gg,fun x => h.point (F x),?_⟩
  intro x hx y hy a ha b hb hxy hab
  have ha' := mem_image_of_mem F ha
  have hb' := mem_image_of_mem F hb
  have hx' := mem_image_of_mem F hx
  have hy' := mem_image_of_mem F hy
  rw [←code_affine_iff F hxy hab]
  constructor
  · rw [←h.prod _ hx' _ hy' (F.injective.ne hxy),←h.prod _ ha' _ hb' (F.injective.ne hab)]
    exact congrArg h.dir
  rw [←h.back _ hx' _ hy' (F.injective.ne hxy),←h.back _ ha' _ hb' (F.injective.ne hab)]
  exact congrArg h.rev

variable {Q : ℕ → ℂ}

structure Distinct (X : Finset ℂ) (Q : ℕ → ℂ) (n : ℕ) : Prop where
  mem : ∀ i≤n, Q i∈X
  sep : ∀ i≤n, ∀ j≤n, Q i=Q j → i=j

theorem Distinct.ne (h : Distinct X Q n) (hij : i<j) (hj : j≤n) : Q j≠Q i :=
  fun he => hij.ne (h.sep _ (by omega) _ hj he.symm)

structure Slide (X : Finset ℂ) (Q : ℕ → ℂ) (n : ℕ) (p b : ℂ)
    : Prop extends Distinct X Q n where
  mem₀ : p∈X
  mem₁ : b∈X
  link : ∀ i<n, Q (i+1)≠p ∧ Q i≠b ∧ code (Q (i+1)-p)=code (Q i-b)

def Chord (Q : ℕ → ℂ) (n : ℕ) := ∀ i j, i+1<j → j<n →
  ∃ u : ℝ, u • (Q j-Q (i+1)) = Q (j+1)-Q i

theorem Slide.chord (h : Slide X Q n p b) (hg : General X) (hx : OnConic X)
    (hn : 5≤X.card) : Chord Q n := by
  obtain ⟨G,gg,f,hf⟩ := chord_product hg hx hn
  have hr (i) (hi : i<n) : f (Q (i+1))*f p=f (Q i)*f b := by
    obtain ⟨hp,hb,he⟩ := h.link i hi
    exact (hf _ (h.mem _ hi) _ h.mem₀ _ (h.mem _ hi.le) _ h.mem₁ hp hb).mp he
  intro i j hij hj
  have hi : i<n := by omega
  have h₀ := h.ne (show i<j+1 by omega) hj
  have h₁ := h.ne hij hj.le
  apply (code_eq_iff (sub_ne_zero.mpr h₀) (sub_ne_zero.mpr h₁)).mp
  rw [hf _ (h.mem _ hj) _ (h.mem _ hi.le) _ (h.mem _ hj.le) _ (h.mem _ hi) h₀ h₁]
  apply mul_right_cancel (b:=f p)
  calc
    _ = f (Q (j+1))*f p*f (Q i) := by ac_rfl
    _ = f (Q j)*(f (Q i)*f b) := by rw [hr j hj];ac_rfl
    _ = _ := by rw [←hr i hi];ac_rfl

end Wiring

end Directions
