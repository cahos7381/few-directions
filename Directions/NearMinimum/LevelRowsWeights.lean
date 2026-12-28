module

public import Directions.NearMinimum.LevelRowsClass

/-!
# A cost attached to each available ordered pair of rotations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}
variable {S₀ E₀ : Finset (G × G)} {K : ℕ}

def options (X : Finset G) := (X.mulStabilizer.erase 1).offDiag

def scan (X : Finset G) (e : G × G) :=
  X.biUnion (fun a => (X.filter fun x => x/a ∉ three e).image (a*·))

def bill (X : Finset G) (S : Finset (G × G)) := ∑ e ∈ S, (scan X e).card

def Table (X : Finset G) (d K : ℕ) :=
  ∃ S ⊆ options X, S.card=d ∧ bill X S=K

theorem scan_mem : z' ∈ scan X' e₀ ↔
    ∃ a∈X', ∃ x∈X', x/a ∉ three e₀ ∧ a*x=z' := by
  simp only [scan,mem_biUnion,mem_image,mem_filter,and_assoc]

theorem option_ok (he : e₀ ∈ options X') :
    e₀.1 ∈ X'.mulStabilizer ∧ e₀.2 ∈ X'.mulStabilizer ∧
    e₀.1≠1 ∧ e₀.2≠1 ∧ e₀.1≠e₀.2 := by
  simp only [options,mem_offDiag,mem_erase] at he
  exact ⟨he.1.2,he.2.1.2,he.1.1,he.2.1.1,he.2.2⟩

theorem scan_shape (hx : X'.Nonempty) (he : e₀ ∈ options X') :
    FullShape X' (scan X' e₀) (three e₀) X'.mulStabilizer := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := option_ok he
  have hg := stabilizer_group hx
  exact ⟨hg,fun _ h => (stabilizer_iff hx).mp h,
    insert_subset hg.one_mem (insert_subset h₁ (singleton_subset_iff.mpr h₂)),
    card_eq_three.mpr ⟨1,_,_,h₃.symm,h₄.symm,h₅,rfl⟩,three_one _,fun _ => scan_mem⟩

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem calculated (h : ∀ e ∈ labels c I T, starts c I T e=points c) :
    bill (points c) (labels c I T)=(colors P I T).card := by
  rw [color_sum cfg c]
  apply sum_congr rfl
  intro e he
  have ht : scan (points c) e=products c I T e := by
    ext z
    rw [scan_mem,products_exact cfg c,h e he]
  rw [ht,products_size cfg c]

theorem table_of_flat (hsq : SquareBound G) (h : Flat P I T d) :
    Table (points c) d (colors P I T).card := by
  refine ⟨labels c I T,?_,flat_labels cfg c hsq h,calculated cfg c
    (fun _ he => flat_starts cfg c hsq h he)⟩
  exact fun _ he => in_options
    (flat_periods cfg c hsq h he) (effective cfg c he)


end Board

end CompleteViews

end Directions
