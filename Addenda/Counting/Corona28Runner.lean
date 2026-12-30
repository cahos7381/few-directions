module

public import Addenda.Counting.Corona28RunnerFibre

/-!
# The exponent one third is attained

For k=3b the support with a punctured first polygon and two full
non-torsion translates has exactly M(b) critical square roots.
There is no factor of two for the two signs of the ambient square root.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {P Q D E S T : Finset ℂ} {h t k b : ℕ} {a g z d x y : ℂ}

theorem runner_catalogue (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1) :
    catalogue (runner g b d)=(catalogue (hole b d)).image (rider g b) := by
  have hv := runner_card hb hg hi hd
  have ho : Odd (runner g b d).card := ⟨3*b-1,by omega⟩
  ext Q
  rw [in_catalogue (runner_unit hb hg hi d) ho,mem_image]
  constructor
  · intro s
    obtain ⟨E,hE,he⟩ := runner_solution hb hg hi hd s
    exact ⟨E,(in_catalogue (hole_unit hb d) (hole_odd hb (double_root hb hd))).mpr hE,he⟩
  rintro ⟨E,hE,rfl⟩
  exact rider_solution hb hg hi hd
    ((in_catalogue (hole_unit hb d) (hole_odd hb (double_root hb hd))).mp hE)

theorem runner_count (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1) :
    (catalogue (runner g b d)).card = (primitiveWords b).card := by
  rw [runner_catalogue hb hg hi hd,←decoded_count hb hd]
  have hs : ∀ E∈catalogue (hole b d), E⊆roots (2*b) := by
    intro E hE
    have hE' := (in_catalogue (hole_unit hb d) (hole_odd hb (double_root hb hd))).mp hE
    exact ((solution_hole hb hd).mp hE').1.sub
  apply card_image_of_injOn
  intro X hX Y hY he
  have h := congrArg (fun Q => tip Q 1 (2*b)) he
  rwa [rider_tip (hs _ hX),rider_tip (hs _ hY)] at h

theorem runner_exact (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1) :
    UnitSet (runner g b d) ∧ RigidChoice (runner g b d) ∧ ¬Punctured (runner g b d) (3*b) ∧
    (runner g b d).card+1=6*b ∧ (catalogue (runner g b d)).card=(primitiveWords b).card :=
  ⟨runner_unit hb hg hi d,runner_rigid hb hg hi hd,runner_not_punctured hb hg hi hd,
    runner_card hb hg hi hd,runner_count hb hg hi hd⟩

theorem runner_exists (hb : 0<b) :
    ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T (3*b) ∧
      T.card+1=6*b ∧ (catalogue T).card=(primitiveWords b).card := by
  obtain ⟨g,hg,hi⟩ := generator
  exact ⟨_,runner_exact hb hg hi (Phase.target_pow hb)⟩

theorem runner_lower (hb : 32768≤b) :
    ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T (3*b) ∧
      T.card+1=6*b ∧ 2^(b-1)≤(catalogue T).card := by
  obtain ⟨T,hu,hr,hp,ht,hc⟩ := runner_exists (by omega : 0<b)
  exact ⟨T,hu,hr,hp,ht,by rw [hc];exact plenty hb⟩

end Directions.Corona
