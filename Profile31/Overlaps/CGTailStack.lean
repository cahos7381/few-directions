/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailSteps
public import Profile31.Overlaps.CGTailLoss
public import Profile31.Overlaps.CGTailChain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! Assemble a stack of matched rows about the central dilate and
telescope the entropy increments. -/

open Fibres Real

variable {A R U : Finset ℂ} {q : ℂ} {M e i j n p w k : ℕ} {f : ℂ → ℂ} {S : ℝ}

def mid (A : Finset ℂ) (q : ℂ) (n : ℕ) := A.image (q^n*·)

def profile (k e n w p j : ℕ) :=
  (k:ℝ)-(distance n j:ℝ)*e+extra n w (j-n) p

theorem mid_card (hq : q ≠ 0) (A : Finset ℂ) (n : ℕ) :
    (mid A q n).card=A.card := card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ hq))

theorem left_track (hq : q ≠ 0) (he : (joint A q).card ≤ e) (hj : j ≤ n) :
    ∃ U f, Track A (mid A q n) q j U f ∧ profile A.card e n w p j ≤ U.card := by
  have hh : Near A e (q*·) :=
    ⟨mul_right_injective₀ hq,(card_le_card subset_union_right).trans he⟩
  let B := mid A q n
  let U := A.filter fun x => q^j*x∈B
  let f (x : ℂ) := q^j*x
  have hf : Function.Injective f := mul_right_injective₀ (pow_ne_zero _ hq)
  have hu : U.image f=B∩mid A q j := by
    unfold U f
    rw [←filter_image (p:=fun x => x∈B),filter_mem_eq_inter,inter_comm]
    rfl
  have ht := row_overlap hh n j
  rw [Fibres.row,Fibres.row,mul_left_iterate,mul_left_iterate] at ht
  change A.card ≤ (B ∩ mid A q j).card+_ at ht
  rw [←hu,card_image_of_injective _ hf] at ht
  refine ⟨U,f,⟨filter_subset ..,hf.injOn,fun _ hx => (mem_filter.mp hx).2,
    fun x _ => by simp [f]⟩,?_⟩
  have hx : (A.card:ℝ) ≤ (U.card:ℝ)+(distance n j:ℝ)*e := by exact_mod_cast ht
  simp only [profile,extra,Nat.sub_eq_zero_of_le hj,Nat.zero_sub,Nat.cast_zero,
    zero_mul,zero_div,add_zero]
  linarith

theorem Track.central (h : Track A A q i U f) (hq : q≠0) (n : ℕ) :
    Track A (mid A q n) q (n+i) U (fun x => q^n*f x) := by
  refine ⟨h.source,?_,fun x hx => mem_image_of_mem _ (h.into x hx),?_⟩
  · intro x hx y hy he
    exact h.injective hx hy (mul_left_cancel₀ (pow_ne_zero _ hq) he)
  intro x hx
  rw [pow_add,mul_assoc,←mul_sub]
  exact flag_power (h.offset x hx) n

theorem stack (hq : q≠0) (hr : Reps A R) (he : (joint A q).card ≤ e)
    (hk : A.card < (n+1)*e) (hw : w ≤ n) (hwp : 2*w*e ≤ M*(long A R M).card)
    (hm : 1 ≤ M) (hj : j < 2*n+1) :
    ∃ U f, Track A (mid A q n) q j U f ∧
      profile A.card e n w (long A R M).card j ≤ U.card := by
  rcases le_total j n with h|h
  · exact left_track hq he h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨U,f,hf,hb⟩ := forward hq hr he hk hw hwp hm (show i≤n by omega)
  refine ⟨U,_,hf.central hq n,?_⟩
  rwa [profile,show distance n (n+i)=i by unfold distance;omega,Nat.add_sub_cancel_left]

theorem sum_extra (hw : w ≤ n) (p : ℕ) :
    ∑ j∈range (2*n+1), extra n w (j-n) p =
      (p:ℝ)*w*((w:ℝ)-1)/8 := by
  let a := n+(n+1-w)
  have hu : ∑ j∈range a, extra n w (j-n) p=0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    have : j-n-(n+1-w)=0 := by unfold a at hj; omega
    simp [extra,this]
  have ht (j : ℕ) : extra n w (a+j-n) p=(j:ℝ)*p/4 := by
    rw [extra,show a+j-n-(n+1-w)=j by unfold a;omega]
  have hv (v : ℕ) : (∑ j∈range v, (j:ℝ)) = (v:ℝ)*(v-1)/2 := by
    induction v with
    | zero => simp
    | succ v ih => rw [sum_range_succ,ih,Nat.cast_add,Nat.cast_one];ring
  rw [show 2*n+1=a+w by unfold a;omega,sum_range_add,hu,zero_add]
  simp only [ht,←sum_div,←sum_mul,hv]
  ring

theorem sum_profile (hw : w ≤ n) (k e p : ℕ) :
    ∑ j∈range (2*n+1), profile k e n w p j =
      (2*(n:ℝ)+1)*k-(n:ℝ)*(n+1)*e+(p:ℝ)*w*((w:ℝ)-1)/8 := by
  unfold profile
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ←sum_mul,distance_sum,sum_extra hw]
  push_cast
  rfl

def error (k D S : ℝ) := 161*k+160*(D*S/k^2)

def width (k e n p w : ℝ) :=
  (2*n+1)*k-n*(n+1)*e+p*w*(w-1)/8

theorem raw (ha : A.Nonempty) (hq : q≠0) (hr : Reps A R)
    (he : (joint A q).card ≤ e) (hk : A.card < (n+1)*e) (hw : w ≤ n)
    (hwp : 2*w*e ≤ M*(long A R M).card) (hm : Peak A R M)
    (hf : FreeTo q (2*n+1)) (hs : 1 ≤ S) :
    width A.card e n (long A R M).card w*log S-
      (2*n+1:ℝ)*error A.card (scale A R M) S ≤ (A.card:ℝ)*log A.card := by
  let p := (long A R M).card
  let K := error A.card (scale A R M) S
  have lh (j : ℕ) (hj : j∈range (2*n+1)) :
      profile A.card e n w p j*log S-K ≤ increment (mid A q n) q j := by
    obtain ⟨U,f,h,hb⟩ := stack hq hr he hk hw hwp hm.pos (mem_range.mp hj)
    change profile A.card e n w p j ≤ (U.card:ℝ) at hb
    have ht := h.gain hq hf (mem_range.mp hj)
    have hx := hm.entropy_subset hr ha (zero_lt_one.trans_le hs) h.source
    unfold K error
    linarith only [ht,hx,mul_le_mul_of_nonneg_right hb (log_nonneg hs)]
  have hh := (sum_le_sum lh).trans (total ..)
  rw [mid_card hq,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,
    sum_profile hw] at hh
  push_cast at hh
  exact hh

end Directions.Critical.ComplexGap.Tail
