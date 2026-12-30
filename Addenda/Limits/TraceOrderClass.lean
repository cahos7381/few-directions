module

public import Addenda.Limits.TraceOrderRealize

/-!
# Uniform divisibility classes contributed by a single large order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}

def fills (n : ℕ) (B : Set ℕ) (d : ℕ) :=
  ∀ M≥primitiveBound n,d∣M → M∈B

def patterned (n : ℕ) (B : Set ℕ) :=
  ∀ N∈B,tinyCost n<N → ∃ d,0<d ∧ d≤tinyCost n ∧ d∣N ∧ fills n B d

theorem cell_orders (hr : stable R) (hp : R P) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re (P : Set ℂ)) (hn : 5≤P.card) (ht : ExactOrder P N) :
    ∃ A : Finset ℂ,∃ ho : 1∈A,A.card=P.card ∧
      N∈AngleSieve.spectrum (anchor ho) (angles A) ∧
      AngleSieve.spectrum (anchor ho) (angles A) ⊆ orders P.card R := by
  obtain ⟨F,hu,ho⟩ := normalize he (by omega)
  have hc := card_image_of_injective P F.injective
  exact ⟨_,ho,hc,marked_spectrum hu ho (by omega) (Margin.exact_image ht F),
    into_orders hr hp ⟨he.general,hx⟩ hn hu ho⟩

theorem class_pattern (hr : stable R) (hn : 5≤n) : patterned n (orders n R) := by
  rintro N ⟨P,rfl,he,hx,hp,ht⟩ hl
  obtain ⟨A,ho,hc,ha,hs⟩ := cell_orders hr hp he hx hn ht
  have hf := Ranging.normal ho
  have hw : Fintype.card A=P.card := (Fintype.card_coe A).trans hc
  have hm := mobile_of_large hf ha (by rwa [hw])
  refine ⟨_,period_pos _ _,(period_le hf).trans (by rw [hw]),spectrum_dvd ha,?_⟩
  intro M hM hm'
  exact hs ((large hf hm (by rwa [hw])).mpr hm')

theorem witness_class (hr : stable R) (hn : 5≤n)
    (ht : N∈orders n R) (hl : tinyCost n<N) (b : ℕ) :
    ∃ K∈orders n R,b<K ∧ K≤escapeBound n b := by
  obtain ⟨P,rfl,he,hx,hp,ht⟩ := ht
  obtain ⟨A,ho,hc,ha,hs⟩ := cell_orders hr hp he hx hn ht
  have hf := Ranging.normal ho
  have hw : Fintype.card A=P.card := (Fintype.card_coe A).trans hc
  obtain ⟨K,hk,hu,hb⟩ := bounded_escape hf (mobile_of_large hf ha (by rwa [hw])) b
  rw [hw] at hb
  exact ⟨K,hs hk,hu,hb⟩

end Turn.Frequency

end Directions
