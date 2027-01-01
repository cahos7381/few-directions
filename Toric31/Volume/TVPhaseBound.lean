/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVGroup

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Shape Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

theorem minimal_torsion (h : Coordinates L q f B) (h₁ : 1∈L) (hn : L.card=d+1) : f=1 := by
  obtain ⟨p,hp,he⟩ := enumerate h₁ hn h.nonzero
  have hi : AlgebraicIndependent ℚ p := by
    refine Basis.independent h.independent zero_lt_one ?_
    intro i
    simpa using group_word he (h.free i) hp
  let ω := Complex.exp (2*Real.pi*Complex.I/f)
  have hw : IsPrimitiveRoot ω f := Complex.isPrimitiveRoot_exp _ h.pos.ne'
  obtain ⟨a,ha⟩ := group_word he (h.roots ω hw.pow_eq_one) hp
  have he' : (mono p a)^f=(mono p 0)^f := by
    rw [←ha,hw.pow_eq_one,Basis.mono_zero,one_pow]
  rw [Basis.unique hi h.pos he',Basis.mono_zero] at ha
  exact Nat.eq_one_of_dvd_one ((hw.pow_eq_one_iff_dvd 1).mp (by rwa [pow_one]))

theorem exponents_card (h : Coordinates L q f B) :
    (L.image (fun x => x^f)).card=B.card := by
  let u : Grid d → ℂ := fun a => (mono q a)^f
  have hin : Function.Injective u := fun _ _ he => Basis.unique h.independent h.pos he
  have hh : L.image (fun x => x^f)=B.image u := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨a,ha,τ,hτ,rfl⟩ := h.cover _ hx
      exact mem_image.mpr ⟨a,ha,by rw [mul_pow,hτ,one_mul]⟩
    intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,τ,hτ,he⟩ := h.realized _ ha
    exact mem_image.mpr ⟨x,hx,by rw [he,mul_pow,hτ,one_mul]⟩
  rw [hh,card_image_of_injective _ hin]

theorem support_bounds (h : Coordinates L q f B) :
    B.card ≤ L.card ∧ L.card ≤ f*B.card := by
  refine ⟨(exponents_card h).symm.le.trans card_image_le,?_⟩
  rw [←phase_product_card h.independent h.pos,←h.base]
  apply card_le_card
  intro z hz
  exact Finset.mem_mul.mpr ⟨1,one_phase h.pos,z,mem_insert_of_mem hz,one_mul z⟩

def PhaseData (d f N m n : ℕ) : Prop :=
  0<f ∧ ((N=1 ∧ m=d+1) ∨ (d+2≤m ∧ m≤d+N)) ∧ m≤n ∧ n≤f*m ∧ (n=d+1 → f=1)

theorem phase_necessary (h : Coordinates L q f B) (h₁ : 1∈L)
    (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial))) :
    PhaseData d f N B.card L.card :=
  ⟨h.pos,possible h.origin h.generate ht,(support_bounds h).1,(support_bounds h).2,
    minimal_torsion h h₁⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
