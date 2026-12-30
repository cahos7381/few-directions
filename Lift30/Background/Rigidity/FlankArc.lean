module

public import Lift30.Background.Results.JamisonCensus

/-!
# A full block of labels may include the exponent equal to the polygon order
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
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem inj_interval (hg : IsPrimitiveRoot g N) (hn : m≤N) :
    Set.InjOn (g^·) (↑(Icc 1 m) : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi,hh⟩ := mem_Icc.mp hi
  obtain ⟨hj,hk⟩ := mem_Icc.mp hj
  change g^i=g^j at he
  have hq := hg.ne_zero (by omega)
  have hv : g^(i-1)=g^(j-1) := by rw [pow_sub₀ _ hq hi,pow_sub₀ _ hq hj,he]
  have := hg.pow_inj (by omega) (by omega) hv
  omega

theorem interval_size (hg : IsPrimitiveRoot g N) (hn : m≤N) :
    ((Icc 1 m).image (g^·)).card=m := by
  rw [card_image_of_injOn (inj_interval hg hn),Nat.card_Icc]
  omega

theorem interval_mem (hg : IsPrimitiveRoot g N) (hn : m≤N)
    (hi : 1 ≤ i) (hj : i<N+N) :
    g^i∈(Icc 1 m).image (g^·) ↔ i≤m ∨ N < i ∧ i≤N+m := by
  by_cases h : i≤N
  · constructor
    · intro hv
      obtain ⟨j,hj',he⟩ := mem_image.mp hv
      have ht : Icc 1 m⊆Icc 1 N := Icc_subset_Icc le_rfl hn
      have hx : j=i := inj_interval hg le_rfl (ht hj') (mem_Icc.mpr ⟨hi,h⟩) he
      exact .inl (hx ▸ (mem_Icc.mp hj').2)
    intro hv
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨hi,by omega⟩)
  have he : g^i=g^(i-N) := by
    rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),hg.pow_eq_one,inv_one,mul_one]
  rw [he]
  constructor
  · intro hv
    obtain ⟨j,hj',heq⟩ := mem_image.mp hv
    have ht : Icc 1 m⊆Icc 1 N := Icc_subset_Icc le_rfl hn
    have hx : j=i-N := inj_interval hg le_rfl (ht hj')
      (mem_Icc.mpr ⟨by omega,by omega⟩) heq
    have := (mem_Icc.mp hj').2
    omega
  intro hv
  exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,by omega⟩)

theorem bounded (hp : 0<N) (hg : IsPrimitiveRoot g N) (ha : A⊆range N) :
    (A.image (g^·)).card=A.card ∧ A.image (g^·)⊆roots N ∧
    (lines (A.image (g^·))).card=((sums A).image (g^·)).card := by
  refine ⟨card_image_of_injOn (hg.injOn_pow.mono ha),
    image_subset_iff.mpr (fun _ _ => power_root hp hg.pow_eq_one _),?_⟩
  rw [card_lines,←prod_card,Run.lift hp hg (fun _ hi => mem_range.mp (ha hi))]

end Turn.Flank

end Directions
