module

public import Directions.NearMinimum.SpreadTransport

/-!
# Coordinate-free expansion for a relation between triangles and observers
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

theorem Expanded.mono (hk : K ≤ k) (he : Expanded m K r n) : Expanded m k r n := by
  rcases he with he|he|he
  · exact Or.inl (he.trans (by gcongr))
  · exact Or.inr (Or.inl (he.trans (by gcongr)))
  exact Or.inr (Or.inr (he.trans (by gcongr)))

theorem Diverse.mono (hk : K ≤ k) (he : Diverse K r n) : Diverse k r n := by
  rcases he with he|he|he
  · exact Or.inl (he.trans (by gcongr))
  · exact Or.inr (Or.inl (he.trans (by gcongr)))
  exact Or.inr (Or.inr (he.trans (by gcongr)))

namespace Family
variable (a : Family P I d₁)
include a

theorem expansion (hp : General P) (ho : O ⊆ P) (hn : 0<O.card) (hr : 0<I.card)
    (hs : ∀ i ∈ I, V i ⊆ O) (hu : Legal I d₁ V)
    (hm : Plentiful (mass I V) I.card O.card) :
    (∃ X ⊆ P, OnConic X ∧ (mass I V)^3 < 128*I.card^2*O.card^2*onTrace I d₁ V X) ∨
      Expanded (mass I V) (observations I d₁ V).card I.card O.card := by
  obtain ⟨F,hf⟩ := shear_separates P
  obtain ⟨b,hd⟩ := a.diagram hp F hf
  have he := b.expansion (V:=moved F V) (image_subset_image (f:=F) ho) (by rw [card_image_of_injective _ F.injective];exact hn)
    hr (fun i hi => image_subset_image (hs i hi)) (Diagram.moved_clean hd ho hs hu)
    (by rw [moved_mass,card_image_of_injective _ F.injective];exact hm)
  rw [moved_mass,card_image_of_injective _ F.injective] at he
  rcases he with ⟨z,hz,hz'⟩|h
  · obtain ⟨Y,hy,hY,h⟩ := trace_back hd V (locus_subset _ z) (on_conic.mpr
      ⟨z,hz,fun _ hx => (mem_filter.mp hx).2⟩)
    rw [h] at hz'
    exact Or.inl ⟨Y,hy,hY,hz'⟩
  exact Or.inr (h.mono (Diagram.moved_records hd hu))

theorem dense (hp : General P) (ho : O ⊆ P) (hn : 10^10 ≤ O.card) (hr : 16 ≤ I.card)
    (hs : ∀ i ∈ I, V i ⊆ O) (hu : Legal I d₁ V) (hm : I.card*O.card ≤ 2*mass I V) :
    (∃ X ⊆ P, OnConic X ∧ I.card*O.card < 1024*onTrace I d₁ V X) ∨
      Diverse (observations I d₁ V).card I.card O.card := by
  have hn' : 0<O.card := by omega
  have hr' : 0<I.card := by omega
  rcases a.expansion hp ho hn' hr' hs hu (dense_scale hn hr hm) with ⟨X,hx,hq,h⟩|h
  · refine Or.inl ⟨X,hx,hq,?_⟩
    by_contra! he
    linarith only [h,Nat.pow_le_pow_left hm 3,Nat.mul_le_mul_left (I.card^2*O.card^2) he]
  exact Or.inr (h.dense hn' hr' hm)

theorem capture (hp : General P) (ho : O ⊆ P) (hg : 0<g) (hn : 10^10*g^2 ≤ O.card)
    (hr : I.card ≤ O.card) (hm : O.card ≤ m) (ht : Z.card ≤ m)
    (he : ∀ i ∈ I, V i ⊆ O) (hu : Legal I d₁ V) (hs : Uses I d₁ V Z)
    (hv : I.card*O.card ≤ g*mass I V) (hh : 0<h) (hc : Stabbing I d₁ O h)
    (hl : Long I.card O.card m (g^2*h)) :
    ∃ X ⊆ P, OnConic X ∧ I.card*O.card < 1024*g^3*onTrace I d₁ V X := by
  obtain ⟨F,hf⟩ := shear_separates P
  obtain ⟨b,hd⟩ := a.diagram hp F hf
  have ht' : (Z.image (asSlope F)).card ≤ m := card_image_le.trans ht
  have hO := card_image_of_injective O F.injective
  have hah : Stabbing I b.d (O.image F) h := by rw [hd];exact hc.move F
  obtain ⟨X,hx,hq,h⟩ := b.capture (V:=moved F V) (image_subset_image (f:=F) ho) hg (hO.symm ▸ hn)
    (hO.symm ▸ hr) (hO.symm ▸ hm) ht' (fun i hi => image_subset_image (he i hi))
    (Diagram.moved_clean hd ho he hu) (Diagram.moved_uses hd hu hs)
    (by rw [moved_mass,hO];exact hv) hh hah (by rw [hO];exact hl)
  obtain ⟨Y,hy,hY,h'⟩ := trace_back hd V hx hq
  rw [h',hO] at h
  exact ⟨Y,hy,hY,h⟩

end Family

end Spread

end Views

end Directions
