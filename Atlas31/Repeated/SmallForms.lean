/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallGoldenThree
public import Atlas31.Repeated.SmallMetals
public import Atlas31.Repeated.SmallOrdinary

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

theorem SmallRate.forms {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q) :
    C.TwelveForms q := by
  have hs : C.s=3 ∨ 4 ≤ C.s := by have := L.size;omega
  by_cases hφ : q^2=q+1
  · exact Or.inr (Or.inr ⟨hφ,hs.imp (fun h => L.golden_three h hφ) (fun h => L.golden_penta h hφ)⟩)
  by_cases hσ : q^2=2*q+1
  · exact Or.inr (Or.inl ⟨hσ,hs.imp (fun h => L.silver_triple h hσ) (fun h => L.silver_quad h hσ)⟩)
  exact Or.inl (L.ordinary_forms hφ hσ)

theorem twelve_forms (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T = 1)
    (hd : ∀ i : ℤ, 1 < C.d i) :
    ∃ q : ℝ, 1 < q ∧ (∀ i, PowerList (C.A i) q) ∧ C.TwelveForms q := by
  obtain ⟨q,hq⟩ := C.common_powers hd
  have L : C.SmallRate q := ⟨hs,ht,hd,hq⟩
  exact ⟨q,L.grow,hq,L.forms⟩

/-- The largest all-multiple fan has fifteen points in one half-turn,
and equality requires the three concentric decagons. -/
theorem multiple_fifteen (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T = 1)
    (hd : ∀ i : ℤ, 1 < C.d i) :
    C.weight ≤ 15 ∧ (C.weight=15 →
      ∃ q : ℝ, 1 < q ∧ q^2=q+1 ∧ (∀ i, PowerList (C.A i) q) ∧ C.PentaForm q) := by
  obtain ⟨q,hg,hq,hf⟩ := C.twelve_forms hs ht hd
  have L : C.SmallRate q := ⟨hs,ht,hd,hq⟩
  have h₃ (m n : ℕ) (r t : ℝ) (h : C.TripleForm m n r t) : C.weight < 15 := by
    have hh := C.weight_le L.width
    rw [h.1] at hh
    omega
  have h₄ (a b : ℝ) (h : C.QuadForm a b) : C.weight < 15 := by
    have hh := C.weight_le (fun i => (h.2.1 i).le)
    rw [h.1] at hh
    omega
  by_cases hp : q^2=q+1 ∧ C.PentaForm q
  · have hh := C.weight_le (fun i => (hp.2.2.1 i).le)
    rw [hp.2.1] at hh
    exact ⟨hh,fun _ => ⟨q,hg,hp.1,hq,hp.2⟩⟩
  suffices C.weight < 15 from ⟨this.le,fun h => (this.ne h).elim⟩
  rcases hf with ⟨_,h|h⟩|⟨_,h|h⟩|⟨he,h|h⟩
  · exact h₃ _ _ _ _ h
  · exact h₄ _ _ h
  · exact h₃ _ _ _ _ h
  · exact h₄ _ _ h
  · rcases h with h|h|h|h|h|h|h <;> exact h₃ _ _ _ _ h
  exact (hp ⟨he,h⟩).elim

end IndexedSpokes

end Directions.Critical
