module

public import Lift30.Background.Groups.ChainFormula

/-!
# The two host catalogues are disjoint and the smaller one is an ordinary bracelet problem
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
open Moduli

theorem dense_exact (hp : 5≤P.card) (hN : 0<N) (hs : N<2*P.card) (hf : FitsOrder P N) :
    ExactOrder P N := by
  obtain ⟨d,he⟩ := hf.least hN hp
  have hc := he.fits.size he.1
  obtain ⟨k,hk⟩ := (he.2 N hN).mp hf
  have hl : k≤1 := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show 2≤k by omega)
    omega
  have h : k≠0 := by rintro rfl;rw [mul_zero] at hk;omega
  rwa [hk,show k=1 by omega,mul_one]

theorem disjoint_host (hn : 5≤n) (hp : 0<m) (hs : m+4≤2*n) :
    Disjoint (host n m m) (host n m (m+2)) := by
  refine disjoint_left.mpr ?_
  intro C h₁ h₂
  obtain ⟨S,ha,rfl⟩ := mem_image.mp h₂
  obtain ⟨T,hb,he⟩ := mem_image.mp h₁
  obtain ⟨hs',hc⟩ := mem_powersetCard.mp (mem_filter.mp ha).1
  have hx := dense_exact (by omega : 5≤S.card) (by omega) (by omega) (plain_fit hs')
  have hf : FitsOrder S m := by
    obtain ⟨L,hL⟩ := affineClass_eq_iff.mp he.symm
    exact ⟨L,by rw [hL];exact (mem_powersetCard.mp (mem_filter.mp hb).1).1⟩
  have := hx.min hp hf
  omega

theorem full_host (hp : 0<m) (hs : m+2<2*n) : host n m m=bracelets m n := by
  unfold host bracelets
  apply congrArg (Finset.image affineClass)
  refine filter_true_of_mem ?_
  intro S h
  obtain ⟨hu,he⟩ := mem_powersetCard.mp h
  rw [card_lines]
  exact (OneLayer.of_dense hp hu (by omega)).card hp

theorem no_host (hp : 0<N) (hs : N+2<2*n) (hm : m≠N) : host n m N=∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro C h
  obtain ⟨S,ha,-⟩ := mem_image.mp h
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  obtain ⟨hu,he⟩ := mem_powersetCard.mp ha
  rw [card_lines] at hc
  exact hm (hc.symm.trans ((OneLayer.of_dense hp hu (by omega)).card hp))

end Turn.Brace

end Directions
