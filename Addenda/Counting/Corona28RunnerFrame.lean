module

public import Addenda.Counting.Corona28ParitySign
public import Addenda.Configurations.Bands28Direction

/-!
# A three-polygon support with exponentially many critical square roots

One point is removed from the first polygon of a non-torsion
three-polygon stack. The hole destroys all its rotational periods.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {P Q D E S T : Finset ℂ} {h t k b : ℕ} {a g z d x y : ℂ}

/-- The direction quotient made from a punctured first polygon
and two full polygons at successive powers of an infinite-order step. -/
def runner (g : ℂ) (b : ℕ) (d : ℂ) :=
  (stack 1 g (2*b) 3 \ layer (2*b) 1) ∪ hole b d

/-- Any critical root of the small punctured polygon extends to the
full second polygon. -/
def rider (g : ℂ) (b : ℕ) (E : Finset ℂ) :=
  (stack 1 g (2*b) 2 \ layer (2*b) 1) ∪ E

theorem root_layer_one (h : ℕ) : layer h 1=roots h := by simp [layer]

theorem runner_layers (g d : ℂ) (b : ℕ) (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) :
    runner g b d = hole b d ∪ layer (2*b) g ∪ layer (2*b) (g^2) := by
  have f : Frame 1 g (2*b) 3 := ⟨norm_one,hg,hi,by omega,by decide⟩
  ext x
  rw [runner,mem_union,mem_sdiff,mem_union,mem_union]
  constructor
  · rintro (⟨hx,hn⟩|hx)
    · obtain ⟨i,hi,hx⟩ := mem_stack.mp hx
      interval_cases i
      · exact (hn (by simpa using hx)).elim
      · exact .inl (.inr (by simpa using hx))
      exact .inr (by simpa using hx)
    exact .inl (.inl hx)
  rintro ((hx|hx)|hx)
  · exact .inr hx
  · have he : x∈layer (2*b) (1*g^1) := by simpa
    exact .inl ⟨Frame.layer_sub (by decide : 1<3) he,disjoint_left.mp
      (f.first_disjoint (by decide : 0<1)) he⟩
  have he : x∈layer (2*b) (1*g^2) := by simpa
  exact .inl ⟨Frame.layer_sub (by decide : 2<3) he,disjoint_left.mp
    (f.first_disjoint (by decide : 0<2)) he⟩

theorem runner_unit (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (d : ℂ) :
    UnitSet (runner g b d) := by
  have f : Frame 1 g (2*b) 3 := ⟨norm_one,hg,hi,by omega,by decide⟩
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · exact f.unit _ (mem_sdiff.mp hz).1
  exact hole_unit hb d _ hz

theorem runner_card (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1) :
    (runner g b d).card+1=6*b := by
  have f : Frame 1 g (2*b) 3 := ⟨norm_one,hg,hi,by omega,by decide⟩
  have hs : hole b d ⊆ layer (2*b) 1 := by rw [root_layer_one];exact erase_subset ..
  rw [runner,card_union_of_disjoint (sdiff_disjoint.mono_right hs),f.outside]
  have := hole_size hb (double_root hb hd)
  omega

theorem runner_one (hb : 0<b) (hd : d^b= -1) (g : ℂ) : 1∈runner g b d := by
  have hn : (1:ℂ)≠d := by
    intro he
    rw [←he,one_pow] at hd
    norm_num at hd
  exact mem_union_right _ (mem_erase.mpr ⟨hn,one_mem_roots (by omega)⟩)

theorem stable_phase (hu : UnitSet P) (h₁ : 1∈P)
    (hs : ∀ x∈P, z*x∈P) : phase z=0 := by
  have hz := hu z (by simpa using hs _ h₁)
  obtain ⟨a,ha,hl⟩ := exists_min_image P phase ⟨1,h₁⟩
  obtain ⟨b,hb,hr⟩ := exists_max_image P phase ⟨1,h₁⟩
  have h₁ := hl _ (hs a ha)
  have h₂ := hr _ (hs b hb)
  rw [phase_mul hz (hu _ ha)] at h₁
  rw [phase_mul hz (hu _ hb)] at h₂
  linarith

theorem runner_rigid (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1) :
    RigidChoice (runner g b d) := by
  intro z hz
  have hu := runner_unit hb hg hi d
  have h₁ := runner_one hb hd g
  have hf := stable_phase hu h₁ hz
  have hn := hu z (by simpa using hz _ h₁)
  have f : Frame 1 g (2*b) 3 := ⟨norm_one,hg,hi,by omega,by decide⟩
  apply hole_rigid hb (double_root hb hd)
  intro x hx
  rcases mem_union.mp (hz _ (mem_union_right _ hx)) with hm|hm
  · obtain ⟨hm,hn'⟩ := mem_sdiff.mp hm
    exfalso
    apply hn'
    rw [f.first_iff hm,phase_mul hn (hole_unit hb d _ hx),hf,zero_add]
    exact layer_phase f.pos norm_one (by rw [root_layer_one];exact (mem_erase.mp hx).2)
  exact hm

theorem runner_not_punctured (hb : 0<b) (hg : ‖g‖=1) (hi : Aperiodic g) (hd : d^b= -1) :
    ¬Punctured (runner g b d) (3*b) := by
  rintro ⟨a,ha,he⟩
  have h₁ := runner_one hb hd g
  have h₂ : g∈runner g b d := by
    rw [runner_layers g d b hb hg hi]
    exact mem_union_left _ (mem_union_right _ ((mem_layer (by omega) (unit_ne hg)).mpr rfl))
  have hf : ∀ x∈runner g b d, phase x=phase a := by
    intro x hx
    rw [he] at hx
    obtain ⟨u,hu,rfl⟩ := mem_shift.mp hx
    exact layer_phase (by omega : 0<2*(3*b)) ha (mem_image_of_mem _ (mem_erase.mp hu).2)
  exact (aperiodic_iff hg).mp hi ((hf _ h₂).trans ((hf _ h₁).symm.trans phase_one))

end Directions.Corona
