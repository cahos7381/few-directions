module

public import Lift30.Background.Rigidity.QuadSumStart

/-!
# One orientation per affine class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem as_insert (g t a b c) : sample g t a b c=
    insert (g^c) (insert (g^b) (insert (g^a) (arc g t))) := by
  rw [sample,indices,shape,image_insert,image_insert,image_insert];rfl

namespace Best
variable (f : Best N t a b c)
include f

theorem rigid (h : Best N t p q r) (hg : IsPrimitiveRoot g N)
    (hx : x≠0) (he : shift x (sample g t a b c)=sample g t p q r) :
    x=1 ∧ a=p ∧ b=q ∧ c=r := by
  obtain ⟨h₁,h₂,h₃⟩ := f.start hg
  have h₄ : x=1 := by
    apply h.anchor hg
    · rw [←he]; exact mem_shift.mpr ⟨_,h₁,mul_one _⟩
    · rw [←he]; exact mem_shift.mpr ⟨_,h₂,rfl⟩
    rw [←he]
    intro ha
    obtain ⟨y,hy,hg'⟩ := mem_shift.mp ha
    exact h₃ (mul_left_cancel₀ hx hg' ▸ hy)
  rw [h₄,shift_one] at he
  have := f.spacing
  have := h.spacing
  have hv (i : ℕ) (hi : i<N) :
      (i < t ∨ i=a ∨ i=b ∨ i=c) ↔ (i < t ∨ i=p ∨ i=q ∨ i=r) := by
    rw [←f.index hg hi,←h.index hg hi,he]
  have := hv a (by omega)
  have := hv b (by omega)
  have := hv c (by omega)
  exact ⟨h₄,by omega⟩

theorem other : Best N t (rev N t c) (rev N t b) (rev N t a) := by
  obtain ⟨ht,ha,hb,hc,hN,h₁,h₂,h₃⟩ := f
  unfold First at h₁
  unfold Second at h₂
  unfold Third at h₃
  constructor
  · exact ht
  · unfold rev;omega
  · unfold rev;omega
  · unfold rev;omega
  · unfold rev;omega
  · unfold First rev;omega
  · unfold Second rev;omega
  unfold Third rev;omega

theorem reverse : rev N t c+rev N t a≤N ↔ N+2*t-2≤a+c := by
  have := f.spacing
  unfold rev
  omega

theorem reflect (hg : IsPrimitiveRoot g N) :
    shift (g^(t-1)) (sample g t a b c)⁻¹=sample g t (rev N t c) (rev N t b) (rev N t a) := by
  have := f.spacing
  have ht := f.length
  have ha := rev_arc ht f.frame.hp hg
  rw [shift,Finset.inv_def] at ha
  simp only [as_insert,shift,Finset.inv_def,image_insert,ha,
    rev_point ht (by omega : t≤a) (by omega : a<N) hg,
    rev_point ht (by omega : t≤b) (by omega : b<N) hg,
    rev_point ht (by omega : t≤c) (by omega : c<N) hg]
  ext z
  simp only [mem_insert]
  tauto

end Best

end Turn.Parts

end Directions
