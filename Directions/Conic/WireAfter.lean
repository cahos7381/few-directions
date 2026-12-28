module

public import Directions.Conic.WireFar

/-!
# Preserving all earlier direction ranks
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

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

def Prefix (A P : Finset ℂ) :=
  ∀ y∈slopeSet P, y∉slopeSet A → ∀ x∈slopeSet A, x<y

theorem Prefix.tick_eq (h : Prefix A P) (hs : A⊆P) (he : Edge A i p q) :
    tick P p q=i := by
  rw [←he.at_tick,tick,tick,rank,rank]
  congr 1
  ext y
  constructor
  · intro hh
    obtain ⟨hy,hl⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨by_contra fun hn => hl.not_gt (h _ hy hn _ he.mem),hl⟩
  intro hh
  obtain ⟨hy,hl⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨image_mono chart (codes_mono hs) hy,hl⟩

theorem Prefix.add (h : Prefix A P) (hs : SymmetricAtZero P) {a : ℝ}
    (ha : ∀ x∈slopeSet A, x≤a) (hp : Beyond (insert 0 P) a p)
    (hf : Fresh (insert 0 P) p) : Prefix A (insert (-p) (insert p P)) := by
  intro y hy hn x hx
  rw [slopeSet,pair_codes hs hf,image_union] at hy
  rcases mem_union.mp hy with hy|hy
  · exact h _ hy hn _ hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  exact (ha _ hx).trans_lt (hp.slope hz)

theorem sep_add (hs : SymmetricAtZero P) (hr : Set.InjOn Complex.re ↑P) {a : ℝ}
    (hp : Beyond (insert 0 P) a p) :
    Set.InjOn Complex.re ↑(insert (-p) (insert p P)) := by
  have h₁ (x : ℂ) (hx : x∈P) := (hp.2 x (mem_insert_of_mem hx)).1
  have h₂ (x : ℂ) (hx : x∈P) : (-p).re < x.re := by
    rw [neg_re]
    have hh := h₁ _ (hs _ hx)
    rw [neg_re] at hh
    linarith
  have h₃ : (-p).re<p.re := by
    have hh := (hp.2 0 (mem_insert_self ..)).1
    rw [zero_re] at hh
    rw [neg_re];linarith
  intro x hx y hy he
  simp only [mem_coe,mem_insert] at hx hy
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · rfl
  · exact (h₃.ne he).elim
  · exact ((h₂ _ hy).ne he).elim
  · exact (h₃.ne he.symm).elim
  · rfl
  · exact ((h₁ _ hy).ne he.symm).elim
  · exact ((h₂ _ hx).ne he.symm).elim
  · exact ((h₁ _ hx).ne he).elim
  exact hr hx hy he

end Local

end Wiring

end Directions
