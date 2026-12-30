module

public import Lift30.Background.Results.JamisonThreshold

/-!
# Uniform regular polygon layers and their direction indices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals


structure Stack (g : ℂ) (h k : ℕ) : Prop where
  unit : ‖g‖=1
  distinct : Distinct (g^h) (2*k)
  width : 2≤k
  depth : 3≤h

theorem Stack.pos (o : Stack g h k) : 0<h := by have := o.depth;omega

theorem Stack.nonzero (o : Stack g h k) : g≠0 := unit_ne o.unit

theorem Stack.norm (o : Stack g h k) : ‖g^h‖=1 := by rw [norm_pow,o.unit,one_pow]

theorem Stack.model (o : Stack g h k) : Sample (layers g h k) g h k 0 := by
  have hk := o.width
  have hh := o.depth
  exact ⟨o.unit,o.distinct,hk,by omega,Subset.rfl,by rw [add_zero,
    layers_size o.pos o.nonzero o.distinct (by omega)]⟩

theorem Stack.size (o : Stack g h k) : (layers g h k).card=k*h := o.model.size

theorem Stack.labels (o : Stack g h k) :
    products (layers g h k)=layers g h (2*k-1) := o.model.labels

theorem Stack.count (o : Stack g h k) :
    (lines (layers g h k)).card=(2*k-1)*h := by rw [card_lines];exact o.model.count

theorem Stack.cost (o : Stack g h k) (s : ℂ) :
    tally (layers g h k) s + (loose (layers g h k) s).card=k*h := by
  have he : loose (layers g h k) s=(layers g h k).filter
      (fun x => ¬ pairedAt (layers g h k) s x) := by
    ext z
    simp [loose,pairedAt]
  rw [he]
  exact (card_filter_add_card_filter_not (s:=layers g h k) (pairedAt (layers g h k) s)).trans o.size

theorem layer_index (hh : 0<h) (hg : g≠0) :
    x∈layers g h k ↔ ∃ i<k, x^h=(g^h)^i := by
  rw [mem_layers]
  constructor
  · rintro ⟨i,hi,u,hu,rfl⟩
    exact ⟨_,hi,by rw [mul_pow,(mem_roots hh).mp hu,mul_one,←pow_mul,mul_comm i,pow_mul]⟩
  rintro ⟨i,hi,he⟩
  refine ⟨_,hi,x/g^i,?_,mul_div_cancel₀ _ (pow_ne_zero _ hg)⟩
  rw [mem_roots hh,div_pow,he,←pow_mul,mul_comm h,pow_mul,div_self (by positivity)]

theorem Stack.label (o : Stack g h k) :
    s∈products (layers g h k) ↔ ∃ i<2*k-1, s^h=(g^h)^i := by
  rw [o.labels,layer_index o.pos o.nonzero]

end Turn.Wheel

end Directions
