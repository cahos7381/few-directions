/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Incidence.MIMinimum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Label IntermediateField Shape Toric.Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid (d+1))} {u x y τ : ℂ}
variable {q : Fin d → ℂ} {L U : Finset ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid (d'+1))} {u' : ℂ}

namespace Coordinates

theorem power (h : Coordinates L u q f B) (hx : x∈generated L) :
    ∃ b : Grid (d+1), x^f=(mono (Fin.cons u q) b)^f := by
  obtain ⟨b,z,hz,rfl⟩ := h.decompose hx
  exact ⟨b,by rw [mul_pow,hz,one_mul]⟩

theorem order_dvd (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') : f∣f' := by
  have hw := Complex.isPrimitiveRoot_exp f h.pos.ne'
  exact (hw.pow_eq_one_iff_dvd f').mp (h'.intrinsic.mpr (h.intrinsic.mp hw.pow_eq_one))

theorem transition_order_eq (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') : f=f' :=
  Nat.dvd_antisymm (h.order_dvd h') (h'.order_dvd h)

theorem power_in (h : Coordinates L u q f B) (hx : x∈L) {b : Grid (d+1)}
    (he : x^f=(mono (Fin.cons u q) b)^f) : b∈B := by
  obtain ⟨a,ha,τ,hτ,rfl⟩ := h.cover x hx
  rw [mul_pow,hτ,one_mul] at he
  exact h.power_injective he ▸ ha

/-- The unique change of exponent coordinates. -/
theorem transition (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    ∃! E : Grid (d+1) ≃ₗ[ℤ] Grid (d'+1), ∀ a, (mono (Fin.cons u q) a)^f = (mono (Fin.cons u' q') (E a))^f := by
  obtain rfl := h.transition_order_eq h'
  choose F hF using fun a : Grid (d+1) => h'.power (Toric.Basis.mono_mem h.free a)
  let U : Grid (d+1) →+ Grid (d'+1) :=
    { toFun := F
      map_zero' := by
        apply h'.power_injective
        dsimp only
        rw [←hF,Toric.Basis.mono_zero,Toric.Basis.mono_zero]
      map_add' := by
        intro a b
        apply h'.power_injective
        dsimp only
        rw [←hF,h.product_add,h'.product_add,mul_pow,mul_pow,hF,hF] }
  have hU : Function.Bijective F := by
    constructor
    · intro a b hab
      apply h.power_injective
      dsimp only
      rw [hF a,hF b,hab]
    intro b
    obtain ⟨a,ha⟩ := h.power (Toric.Basis.mono_mem h'.free b)
    exact ⟨a,h'.power_injective ((hF a).symm.trans ha.symm)⟩
  refine ⟨LinearEquiv.ofBijective U.toIntLinearMap hU,hF,?_⟩
  intro E hE
  ext a i
  exact congrFun (h'.power_injective ((hE a).symm.trans (hF a))) i

theorem isomorphism (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    ∃ E : Grid (d+1) ≃ₗ[ℤ] Grid (d'+1), B.image E = B' ∧ ∀ a, (mono (Fin.cons u q) a)^f = (mono (Fin.cons u' q') (E a))^f := by
  obtain rfl := h.transition_order_eq h'
  obtain ⟨E,hE,_⟩ := h.transition h'
  refine ⟨E,?_,hE⟩
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,t,ht,hxt⟩ := h.realized a ha
    apply h'.power_in hx
    rw [hxt,mul_pow,ht,one_mul,hE]
  intro hb
  obtain ⟨x,hx,t,ht,hxt⟩ := h'.realized b hb
  refine mem_image.mpr ⟨E.symm b,h.power_in hx ?_,E.apply_symm_apply _⟩
  rw [hxt,mul_pow,ht,one_mul,hE,E.apply_symm_apply]

theorem transition_dimension (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    d = d' := by
  obtain ⟨E,_⟩ := h.isomorphism h'
  simpa only [Grid,Module.finrank_pi,Fintype.card_fin,add_left_inj,add_right_inj] using E.finrank_eq

theorem transition_sum_card (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B')
    (n : ℕ) : (n • B).card = (n • B').card := by
  obtain ⟨E,hE,_⟩ := h.isomorphism h'
  rw [←card_image_of_injective _ E.injective,image_nsmul,hE]

theorem card_eq (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B') :
    B.card=B'.card := by
  simpa only [one_smul] using h.transition_sum_card h' 1

theorem normalized_eq (h : Coordinates L u q f B) (h' : Coordinates L u' q' f' B')
    {N' : ℕ}
    (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
      atTop (𝓝 ((N:ℝ)/(d+1).factorial)))
    (ht' : Tendsto (fun n : ℕ => ((n • B').card:ℝ)/(n:ℝ)^(d'+1))
      atTop (𝓝 ((N':ℝ)/(d'+1).factorial))) : N=N' := by
  obtain rfl := h.transition_dimension h'
  simp_rw [h.transition_sum_card h'] at ht
  have he := tendsto_nhds_unique ht ht'
  exact_mod_cast (div_left_inj₀ (by positivity : ((d+1).factorial : ℝ)≠0)).mp he

end Coordinates

end Mixed

end ComplexGap


end Directions.Critical
