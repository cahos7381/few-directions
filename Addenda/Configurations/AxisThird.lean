module

public import Addenda.Configurations.AxisConnect

/-!
# Three selected vertices determine the remaining vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

theorem Pair.figure_gen (q : Pair O A u (-u)) : General (figure A u) :=
  q.gen.mono (insert_subset q.right (insert_subset q.left q.sub))

theorem Pair.localize (q : Pair O A u (-u)) : Pair (figure A u) A u (-u) :=
  figure_pair q.unit q.figure_gen (fun h => q.diff (by simp [h])) q.first

theorem Pair.adjoin_size (q : Pair O A u (-u)) (hs : X ⊆ A) :
    (figure X u).card = X.card+2 := size (fun _ h => q.unit _ (hs h))
      (fun h => q.diff (by simp [h])) q.first

theorem Pair.quad_complete (q : Pair O A u (-u)) (ha : 7 ≤ A.card)
    (hs : X ⊆ A) (hx : X.card = 4) (he : OnConic (figure X u)) :
    Complete (figure A u) (figure X u) := by
  have hf := q.localize.full (by omega) (figure_out q.unit q.first)
  have hm : figure X u ⊆ figure A u := insert_subset_insert _ (insert_subset_insert _ hs)
  have hn := q.adjoin_size hs
  obtain ⟨B,hB,hb⟩ := exists_trace hm (q.figure_gen.mono hm) (by omega) he
  have hu : u ∉ A := fun h => q.ul h rfl
  have ht := hf.small hB (by intro e;exact hu (e.symm ▸ hb (Trim.plus X u)))
  rw [figure_out q.unit q.first] at ht
  have := show ({u,-u} : Finset ℂ).card ≤ 2 from card_le_two
  rwa [eq_of_subset_of_card_le hb (by omega)]

theorem Pair.three (q : Pair O A u (-u)) (ha : 7 ≤ A.card)
    (hx : X ∈ remainder A u) (hy : Y ∈ remainder A u)
    (hs : B ⊆ X) (ht : B ⊆ Y) (hb : B.card = 3) : X = Y := by
  obtain ⟨h₁,h₂,h₃,_⟩ := mem_rem.mp hx
  obtain ⟨h₄,h₅,h₆,_⟩ := mem_rem.mp hy
  have hc := (q.quad_complete ha h₁ h₂ h₃).unique (q.quad_complete ha h₄ h₅ h₆)
    (X := figure B u) (by rw [q.adjoin_size (hs.trans h₁),hb])
    (insert_subset_insert _ (insert_subset_insert _ hs))
    (insert_subset_insert _ (insert_subset_insert _ ht))
  have h (X) (hX : X ⊆ A) : figure X u ∩ A = X := by
    have hu : u ∉ A := fun h => q.ul h rfl
    have hv : -u ∉ A := fun h => q.vr h rfl
    ext x
    simp only [figure,mem_inter,mem_insert]
    grind
  exact (h _ h₁).symm.trans ((congrArg (· ∩ A) hc).trans (h _ h₄))

end Trace

end Directions
