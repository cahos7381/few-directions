module

public import Lift30.Background.Rigidity.FlankReflect

/-!
# Choosing exactly one representative by the two unwrapped exponents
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
def Direct (N t b c : ℕ) := 2*t-2≤b ∧ b+t≤c ∧ b+c≤N

theorem Direct.layout (h : Direct N t b c) (ht : 3≤t) : Layout N t b c := by
  unfold Direct at h
  unfold Layout
  omega

theorem Layout.either (h : Layout N t b c) (ht : 3≤t) :
    Direct N t b c ∨ Direct N t (rev N t c) (rev N t b) := by
  obtain ⟨hv,hw,-⟩ := h.other ht
  rcases h.2.2.2 with hx|hx
  · exact .inl ⟨h.1,h.2.1,hx⟩
  exact .inr ⟨hv,hw,(h.swap_sum ht).mpr hx⟩

theorem Layout.equivalence (f : Layout N t b c) (h : Layout N t p q) (ht : 3≤t)
    (hg : IsPrimitiveRoot g N) :
    affineClass (vertices g t b c)=affineClass (vertices g t p q) ↔
      b=p ∧ c=q ∨ rev N t c=p ∧ rev N t b=q := by
  have hp : 0<N := by have := f.lower ht;omega
  have hu : UnitSet (vertices g t b c) :=
    fun _ hx => roots_unit hp ((layout_valid ht f hg).1 hx)
  have hv : UnitSet (vertices g t p q) :=
    fun _ hx => roots_unit hp ((layout_valid ht h hg).1 hx)
  have hc := (layout_valid ht f hg).2.2.1
  constructor
  · intro he
    obtain ⟨x,hx,ha|ha⟩ := (affine_iff hu hv (by omega)).mp he
    · exact .inl (f.rigid h ht hg hx ha).2
    have hn := pow_ne_zero (t-1) (hg.ne_zero hp.ne')
    refine .inr ((f.other ht).rigid h ht hg (div_ne_zero hx hn) ?_).2
    rw [←f.reflect ht hg,shift_comp,div_mul_cancel₀ _ hn,ha]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact (f.reflected_class ht hg).symm

theorem Direct.unique (f : Direct N t b c) (h : Direct N t p q) (ht : 3≤t)
    (hg : IsPrimitiveRoot g N) (he : affineClass (vertices g t b c)=affineClass (vertices g t p q)) :
    b=p ∧ c=q := by
  have hu := f.layout ht
  rcases (hu.equivalence (h.layout ht) ht hg).mp he with ha|⟨rfl,rfl⟩
  · exact ha
  have := (hu.swap_sum ht).mp h.2.2
  have := f.2.2
  omega

theorem Layout.asymmetric (f : Layout N t b c) (ht : 3≤t) (hg : IsPrimitiveRoot g N)
    {x : ℂ} (hx : x≠0) : shift x (vertices g t b c)⁻¹≠vertices g t b c := by
  intro he
  have hp : 0<N := by have := f.lower ht;omega
  have hn := pow_ne_zero (t-1) (hg.ne_zero hp.ne')
  have h : shift (x/g^(t-1)) (vertices g t (rev N t c) (rev N t b))=vertices g t b c := by
    rw [←f.reflect ht hg,shift_comp,div_mul_cancel₀ _ hn,he]
  obtain ⟨-,hb,hc⟩ := (f.other ht).rigid f ht hg (div_ne_zero hx hn) h
  unfold rev at hb hc
  unfold Layout at f
  omega

end Turn.Flank

end Directions
