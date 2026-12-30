module

public import Lift30.Background.Rigidity.PrismSelect

/-!
# Exact number of subsets with two fixed missing labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
theorem pair_iff (hr : 0<r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    Pair S r d δ ↔ Border S (2*r*d) ∧ absent S (2*r*d)={1,δ} := by
  constructor
  · exact fun f => ⟨f.border,cut_gaps f.large f.toCut⟩
  rintro ⟨e,h⟩
  refine ⟨⟨e.sub,e.size,e.fixed (a:=1) (by simp [h]) (one_mem_roots e.pos) (by simp),
    (mem_sdiff.mp (show δ∈absent S (2*r*d) by simp [h])).1,hg.ne_one hd,?_⟩,
    hr,hd,ho,hg⟩
  exact fun x hx y hy he => e.equal hx hy (by simpa [h] using he)

def family (N : ℕ) (δ : ℂ) := (roots N).powerset.filter fun S =>
  Border S N ∧ absent S N={1,δ}

theorem mem_family : S∈family N δ ↔ Border S N ∧ absent S N={1,δ} := by
  rw [family,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun h => h.1.sub

theorem count_family (hr : 0<r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    (family (2*r*d) δ).card=2^(r-1) := by
  obtain ⟨U,s⟩ : ∃ U, Slice U r :=
    ⟨_,open_choice (Complex.isPrimitiveRoot_exp (2*r) (by omega)) hr⟩
  let W := fun V => make r d δ (select U V)
  have hw (V) (h : V⊆U) : choices (W V) d=select U V :=
    choices_assemble (s.select h) (by omega) (unstep (by omega) ho hg)
  have he : family (2*r*d) δ=U.powerset.image W := by
    ext S
    rw [mem_family,←pair_iff hr hd ho hg,mem_image]
    constructor
    · intro f
      refine ⟨choices S d ∩ U,mem_powerset.mpr inter_subset_right,?_⟩
      unfold W
      rw [s.induced f.slice,f.reconstruct]
    rintro ⟨V,hV,rfl⟩
    exact make_pair (s.select (mem_powerset.mp hV)) hd ho hg
  have hi : Set.InjOn W (↑U.powerset) := by
    intro V hv T ht heq
    have hv' := mem_powerset.mp hv
    have ht' := mem_powerset.mp ht
    rw [←s.back hv',←s.back ht',←hw V hv',←hw T ht',heq]
  rw [he,card_image_iff.mpr hi,card_powerset,s.size]

end Turn.Rim

end Directions
