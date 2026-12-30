module

public import Lift30.Background.Rigidity.CloseDepthParity
public import Lift30.Background.Rigidity.CloseDepthCharge

/-!
# A short hop can always reach the reciprocal fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


theorem Hop.primitive (h : Hop g N) (hn : 0<N) :
    ∃ w, IsPrimitiveRoot w N ∧ (g=w ∨ g=w^2) := by
  obtain ⟨w,he,hh⟩ := h
  refine ⟨_,?_,hh⟩
  rcases he with rfl|rfl
  · exact base_prim hn
  exact (base_prim hn).inv

theorem Hop.ne (h : Hop g N) (hn : 0<N) : g≠0 := by
  obtain ⟨w,hw,hg⟩ := h.primitive hn
  rcases hg with rfl|rfl
  · exact hw.ne_zero hn.ne'
  exact pow_ne_zero _ (hw.ne_zero hn.ne')

theorem Hop.reciprocal (h : Hop g N) (hn : 0<N) (hx : x∈roots N) :
    ∃ k : ℕ, x*g^k=x⁻¹ := by
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨w,hw,hg⟩ := h.primitive hn
  obtain ⟨j,-,hj⟩ := hw.eq_pow_of_pow_eq_one ((mem_roots hn).mp (inv_mem_roots hn hx))
  have he : x*(w^j)^2=x⁻¹ := by
    rw [hj,sq,←mul_assoc,mul_inv_cancel₀ (unit_ne (roots_unit hn hx)),one_mul]
  rcases hg with rfl|rfl
  · exact ⟨j*2,by rwa [pow_mul]⟩
  exact ⟨j,by rwa [←pow_mul,mul_comm 2,pow_mul]⟩

theorem Pair.trip (f : Pair S r d δ) (hg : Hop g (2*r*d)) (hv : v∈choices S d) :
    ∃ k, Trek (shadow S d) v (g^d) k := by
  obtain ⟨⟨x,hx,he⟩,-⟩ := choices_mem.mp hv
  obtain ⟨k,hk⟩ := hg.reciprocal f.hp (f.sub hx)
  apply trek_exists (mem_sdiff.mp hv).1
  refine ⟨k,?_⟩
  rw [←step_project he,hk,inv_pow,he]
  intro ha
  exact f.slice.avoid _ hv (choices_mem.mpr ⟨mem_image.mp ha,
    (sides_mem.mp (inverse_side f.width (f.base hv))).2⟩)

theorem Pair.loaded (f : Pair S r d δ) (hv : v∈choices S d) :
    (loadAt S d v).card=d := by
  refine Eq.trans ?_ (lift_fibre f.width f.pos (sides_mem.mp (f.base hv)).1)
  congr 1
  ext z
  rw [mem_loadAt,mem_filter]
  refine ⟨fun h => ⟨f.sub h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  apply (f.recovered (by rw [h.2];exact (choices_mem.mp hv).2)).mpr
  rwa [h.2]

end Turn.Rim

end Directions
