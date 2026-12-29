module

public import Directions.Arithmetic.CoronaHalf

/-!
# Keeping the two prescribed labels out of the off-diagonal products
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


variable {δ : ℂ}

theorem short_label (hg : IsPrimitiveRoot g (2*r)) (hr : 1<r) (hk : 2*k=r+1)
    (hi : i<k) (hj : j<k) (he : g^i * g^j=1 ∨ g^i * g^j=g^(r-1)) : i=j := by
  rw [←pow_add] at he
  rcases he with h|h
  · have := hg.pow_inj (show i+j<2*r by omega) (show 0<2*r by omega) (h.trans (pow_zero _).symm)
    omega
  have := hg.pow_inj (by omega) (by omega) h
  omega

theorem cross_label (hg : IsPrimitiveRoot g (2*r)) (hr : 1<r) (hk : 2*k=r+1)
    (hi : i<k) (hj : j<k) (he : -(g^i * g^j)=1 ∨ -(g^i * g^j)=g^(r-1)) : False := by
  rw [←pow_add] at he
  rcases he with h|h
  · exact power_separate hg (i:=0) (j:=i+j) (by omega) (by omega)
      ((pow_zero _).trans h.symm)
  exact power_separate hg (by omega) (by omega) h.symm

theorem short_avoids (hg : IsPrimitiveRoot g (2*r)) (hr : 1<r) (hk : 2*k=r+1)
    (ha : α∈pairedArc g k) (hb : β∈pairedArc g k)
    (he : α*β=1 ∨ α*β=g^(r-1)) : α=β := by
  obtain ⟨i,hi,ha⟩ := mem_paired.mp ha
  obtain ⟨j,hj,hb⟩ := mem_paired.mp hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rw [short_label hg hr hk hi hj he]
  · simp only [mul_neg] at he
    exact (cross_label hg hr hk hi hj he).elim
  · simp only [neg_mul] at he
    exact (cross_label hg hr hk hi hj he).elim
  simp only [neg_mul_neg] at he
  rw [short_label hg hr hk hi hj he]

theorem positive_avoids (ha : ‖α‖=1) (ha' : 0<(α^r).im) (hb : 0≤(β^r).im)
    (he : (α*β)^r=1) : False := by
  rw [mul_pow] at he
  have hu : ‖α^r‖=1 := by rw [norm_pow,ha,one_pow]
  have hc := mul_left_cancel₀ (unit_ne hu) (he.trans (unit_conj hu).symm)
  rw [hc,conj_im] at hb
  exact ha'.not_ge (neg_nonneg.mp hb)

structure Cut (S : Finset ℂ) (h : ℕ) (δ : ℂ) : Prop where
  sub : S⊆roots h
  size : 2*S.card=h+2
  one : 1∈S
  second : δ∈roots h
  ne : δ≠1
  forbid : ∀ a∈S, ∀ b∈S, a*b=1 ∨ a*b=δ → a=b

theorem make_cut (hh : 0<h) (hd : 2*r∣h) (hg : IsPrimitiveRoot g (2*r))
    (hr : 1<r) (hk : 2*k=r+1) :
    Cut (pairedArc g k ∪ upperPart h r) h (g^(r-1)) := by
  have hp : 0<r := by omega
  have hl := paired_unit hg hp k
  have hs : pairedArc g k ∪ upperPart h r ⊆ roots h :=
    union_subset (hl.trans (sub_roots (by omega) hh hd)) (filter_subset ..)
  have hr' : (g^(r-1))^r=1 := by
    rw [←pow_mul,show (r-1)*r=(2*r)*(k-1) by
      rw [mul_comm 2,mul_assoc,show 2*(k-1)=r-1 by omega,mul_comm],pow_mul,hg.pow_eq_one,one_pow]
  have ht (a) (ha : a∈pairedArc g k ∪ upperPart h r) : 0≤(a^r).im := by
    rcases mem_union.mp ha with ha|ha
    · exact ((real_power hp (roots_unit (by omega) (hl ha))).mp (hl ha)).ge
    exact (mem_filter.mp ha).2.le
  refine ⟨hs,?_,mem_union_left _ (mem_paired.mpr ⟨0,by omega,.inl (pow_zero _)⟩),
    sub_roots hp hh (dvd_trans (dvd_mul_left ..) hd) ((mem_roots hp).mpr hr'),
    hg.pow_ne_one_of_pos_of_lt (by omega) (by omega),?_⟩
  · rw [card_union_of_disjoint ((upper_avoids hp hh).symm.mono_left hl),
      paired_size hg (by omega)]
    have := upper_count hp hh hd
    omega
  intro a ha b hb he
  have he' : (a*b)^r=1 := he.elim (fun h => by rw [h,one_pow]) (fun h => by rw [h,hr'])
  have ha' := (mem_union.mp ha).resolve_right fun ha' =>
    positive_avoids (roots_unit hh (hs ha)) (mem_filter.mp ha').2 (ht _ hb) he'
  have hb' := (mem_union.mp hb).resolve_right fun hb' =>
    positive_avoids (roots_unit hh (hs hb)) (mem_filter.mp hb').2 (ht _ ha)
      (by rwa [mul_comm])
  exact short_avoids hg hr hk ha' hb' he

end Turn.Critical

end Directions
