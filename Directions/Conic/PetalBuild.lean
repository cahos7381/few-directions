module

public import Directions.Conic.PetalDivides

/-!
# Every admissible finite order and arbitrary vertex deletions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem order_step (hc : Counts n m h k r) (ha : m<N) (hs : h∣N)
    (hg : IsPrimitiveRoot g N) : Distinct (g^h) (2*k) := by
  have hl := hc.next hs ha
  intro j hj hj' he
  apply hg.pow_ne_one_of_pos_of_lt (Nat.mul_pos hj hc.1).ne'
    ((Nat.mul_lt_mul_of_pos_right hj' hc.1).trans_le hl)
  rw [mul_comm,pow_mul,he]

theorem Counts.select (hc : Counts n m h k r) (hl : m+5≤2*n)
    (ha : m<N) (hs : h∣N) (hg : IsPrimitiveRoot g N) :
    ∃ S : Finset ℂ, S.card=n ∧ Sample S g h k r := by
  have hp : 0<N := by omega
  have hu := roots_unit hp ((mem_roots hp).mpr hg.pow_eq_one)
  have hd := order_step hc ha hs hg
  have he := layers_size hc.1 (unit_ne hu) hd (show k≤2*k by omega)
  have := hc.2.2.1
  obtain ⟨S,hS,hc'⟩ := exists_subset_card_eq (by omega : n≤(layers g h k).card)
  exact ⟨S,hc',hu,hd,hc.2.1,hc.thick hl,hS,by omega⟩

theorem Sample.exact (f : Sample S g h k r) (he : P.image F=S)
    (hn : 5≤P.card) (hN : 0<N) (hs : h∣N) (hg : IsPrimitiveRoot g N) : ExactOrder P N := by
  refine ⟨hN,fun j hj => ?_⟩
  rw [f.order_iff he hn hj]
  exact ⟨fun h => hg.dvd_of_pow_eq_one _ h.2,fun h => ⟨hs.trans h,
    (hg.pow_eq_one_iff_dvd j).mpr h⟩⟩

theorem Counts.realize (hc : Counts n m h k r) (hn : 5≤n) (hl : m+5≤2*n)
    (ha : m<N) (hs : h∣N) :
    ∃ P : Finset ℂ, P.card=n ∧ Set.InjOn Complex.re ↑P ∧ (lines P).card=m ∧ ExactOrder P N := by
  have hp : 0<N := by omega
  have hg : IsPrimitiveRoot (cexp (2*Real.pi*Complex.I/N)) N := isPrimitiveRoot_exp _ hp.ne'
  obtain ⟨S,hS,f⟩ := hc.select hl ha hs hg
  obtain ⟨F,-,-,-,hi⟩ := Wiring.Local.shear_zero S
  have hh := card_image_of_injective S F.injective
  refine ⟨S.image F,hh.trans hS,hi,?_,f.exact (F:=F.symm) ?_ (by omega) hp hs hg⟩
  · rw [card_lines,card_codes_affine,f.count,hc.2.2.2.1]
  simp [image_image,Function.comp_def]

theorem Counts.obstruct (hc : Counts n m h k r) (hn : 5≤n) (hl : m+5≤2*n) :
    ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ (lines P).card=m ∧
      ¬FitsOrder P m := by
  have ha : m<m+h := Nat.lt_add_of_pos_right hc.1
  obtain ⟨P,hp,-,hm,hN⟩ := hc.realize hn hl ha (dvd_add hc.price (dvd_refl h))
  have := hc.n_le
  exact ⟨P,hp,hN.fits.ellipse hN.1,hm,fun he => ha.not_ge (hN.min (by omega) he)⟩

end Turn.Petals

end Directions
