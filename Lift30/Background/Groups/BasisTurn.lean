module

public import Lift30.Background.Groups.BasisRange

/-!
# A single exponent set works at every host order and gives one arc of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Full

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M L₀ : ℕ}

theorem interval_image (g : ℂ) (m : ℕ) : (Icc 1 m).image (g^·)=shift g (arc g m) := by
  ext z
  rw [mem_image,mem_shift]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_Icc] at hi
    refine ⟨_,mem_arc.mpr ⟨i-1,by omega,rfl⟩,?_⟩
    rw [←pow_succ',show i-1+1=i by omega]
  rintro ⟨y,hy,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  exact ⟨i+1,mem_Icc.mpr (by omega),pow_succ' ..⟩

theorem FullModel.data (f : FullModel A n m a) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hN : m≤N) : A.image (g^·)⊆roots N ∧ arc g a⊆A.image (g^·) ∧
    (A.image (g^·)).card=n ∧ products (A.image (g^·))=shift g (arc g m) ∧
    (lines (A.image (g^·))).card=m := by
  have hl : ∀ i∈A, i<N := fun _ hi => (mem_range.mp (f.span hi)).trans_le hN
  have hh : products (A.image (g^·))=shift g (arc g m) := by
    rw [lift hp hg hl,f.sums_eq,interval_image]
  refine ⟨image_subset_iff.mpr (fun i _ => power_root hp hg.pow_eq_one i),
    image_mono _ f.start,?_,hh,?_⟩
  · exact (card_image_of_injOn (fun _ hi _ hj => hg.pow_inj (hl _ hi) (hl _ hj))).trans f.size
  rw [card_lines,←prod_card,hh,shift_size (hg.ne_zero hp.ne')]
  exact (card_image_of_injOn (fun _ hi _ hj => hg.pow_inj ((mem_range.mp hi).trans_le hN)
    ((mem_range.mp hj).trans_le hN))).trans (card_range _)

theorem FullModel.has (f : FullModel A n m a) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hN : m≤N) (hk : k≤a) : Run.Has g N n m k := by
  obtain ⟨h₁,h₂,h₃,-,h₅⟩ := f.data hp hg hN
  exact ⟨_,h₁,(image_mono _ (range_mono hk)).trans h₂,h₃,h₅⟩

end Turn.Full

end Directions
