module

public import Lift30.Background.Rigidity.FlankOrientation

/-!
# Anchored extremizers and their trivial affine automorphism group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def peak (g : ℂ) (N t : ℕ) := (powersetCard (t+2) (roots N)).filter fun S =>
  arc g t⊆S ∧ (lines S).card=4*t-2

theorem peak_iff : S∈peak g N t ↔ S⊆roots N ∧ arc g t⊆S ∧ S.card=t+2 ∧ (lines S).card=4*t-2 := by
  rw [peak,mem_filter,mem_powersetCard]
  tauto

theorem model (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    S∈peak g N t ↔ ∃ b c, Layout N t b c ∧ S=vertices g t b c := by
  rw [peak_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨hs,ha,he,hm⟩
    obtain ⟨b,c,hb,hc,hN,rfl⟩ := two_form hp hg hs ha he
    exact ⟨_,_,(layout_iff ht hb hc hN hg).mp hm,rfl⟩
  rintro ⟨b,c,hf,rfl⟩
  exact layout_valid ht hf hg

theorem no_symmetry (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) (he : S.image F=S) : F=AffineEquiv.refl ℝ ℂ := by
  obtain ⟨hb,-,hc,-⟩ := peak_iff.mp hs
  have h := Brace.member hp hb (by omega) (F:=F) (by rwa [he])
  have hu : UnitSet S := fun _ hx => roots_unit hp (hb hx)
  obtain ⟨b,c,hf,rfl⟩ := (model ht hp hg).mp hs
  rcases Brace.group_mem.mp h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · have hn := unit_ne (roots_unit hp hx)
    rw [←shift_rotate hn] at he
    rw [(hf.rigid hf ht hg hn he).1,Symmetry.rotation_one]
  have hn := unit_ne (roots_unit hp hx)
  rw [←shift_reflect hu hn] at he
  exact (hf.asymmetric ht hg hn he).elim

def front (g : ℂ) (N t : ℕ) := (peak g N t).filter fun S =>
  ∃ b c, Direct N t b c ∧ S=vertices g t b c

theorem front_mem (ht : 3≤t) (hg : IsPrimitiveRoot g N) :
    S∈front g N t ↔ ∃ b c, Direct N t b c ∧ S=vertices g t b c := by
  rw [front,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨b,c,h,rfl⟩
  exact peak_iff.mpr (layout_valid ht (h.layout ht) hg)

end Turn.Flank

end Directions
