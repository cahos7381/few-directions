module

public import Lift30.Background.Groups.ChainAxis

/-!
# Fixed vertices of axes through a regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
theorem mirror (hp : 0<N) (hc : c∈roots N) : Mirror (roots N) (reflection c) := by
  have hu := roots_unit hp hc
  have hn := unit_ne hu
  have he := maps hp (group_mem.mpr (.inr ⟨c,hc,rfl⟩))
  refine ⟨fun _ hx => he.subset (mem_image_of_mem _ hx),?_⟩
  intro z _
  rw [reflection_apply hn,reflection_apply hn,map_mul,conj_conj,←mul_assoc,unit_conj hu,one_mul]

theorem fixed_square (hp : 0<N) (hc : c∈roots N) (hx : x∈roots N) :
    reflection c x=x ↔ x^2=c := by
  have hu := roots_unit hp hx
  rw [reflection_apply (unit_ne (roots_unit hp hc)),
    ←inv_eq_of_mul_eq_one_right (unit_conj hu),←div_eq_mul_inv,div_eq_iff (unit_ne hu),sq,eq_comm]

theorem odd_reflect (ho : Odd N) (hn : 0<n) (hc : c∈roots N) :
    (Phase.fixedSets (roots N) n (reflection c)).card=oneFix N n := by
  have hp := ho.pos
  let x := c^((N+1)/2)
  have hx : x∈roots N := power_root hp ((mem_roots hp).mp hc) _
  have he : x^2=c := by
    unfold x
    rw [←pow_mul,show (N+1)/2*2=N+1 by rw [Nat.odd_iff] at ho;omega,pow_succ,
      (mem_roots hp).mp hc,one_mul]
  have hs : ∀ z∈roots N, reflection c z=z → z=x := by
    intro z hz he'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (((fixed_square hp hc hz).mp he').trans he.symm)
      with h|rfl
    · exact h
    rw [mem_roots hp,ho.neg_pow,(mem_roots hp).mp hx] at hz
    norm_num at hz
  simpa only [card_roots hp] using (mirror hp hc).single hx ((fixed_square hp hc hx).mpr he) hs hn

theorem even_reflect (hl : 0<l) (hn : 2≤n) (hc : c∈roots (2*l)) (hs : c∈roots l) :
    (Phase.fixedSets (roots (2*l)) n (reflection c)).card=twoFix (2*l) n := by
  have hp : 0<2*l := by omega
  obtain ⟨x,hx,he⟩ := square_root hl hs
  have hy : -x∈roots (2*l) := by
    rw [mem_roots hp,(even_two_mul l).neg_pow];exact (mem_roots hp).mp hx
  have hne : x≠-x := fun h => unit_ne (roots_unit hp hx) (neg_eq_self.mp h.symm)
  have hv : ∀ z∈roots (2*l), reflection c z=z → z=x ∨ z= -x := by
    intro z hz hz'
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (((fixed_square hp hc hz).mp hz').trans he.symm)
  simpa only [card_roots hp] using (mirror hp hc).pair hx hy hne
    ((fixed_square hp hc hx).mpr he) ((fixed_square hp hc hy).mpr (by rwa [neg_sq])) hv hn

theorem even_free (hl : 0<l) (n) (hc : c∈roots (2*l)) (hs : c∉roots l) :
    (Phase.fixedSets (roots (2*l)) n (reflection c)).card=noFix (2*l) n := by
  have hp : 0<2*l := by omega
  have hv : ∀ x∈roots (2*l), reflection c x≠x := by
    intro x hx he
    apply hs
    rw [mem_roots hl,←(fixed_square hp hc hx).mp he,←pow_mul]
    exact (mem_roots hp).mp hx
  simpa only [card_roots hp] using (mirror hp hc).free hv n

end Turn.Brace

end Directions
