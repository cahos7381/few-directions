module

public import Lift30.Background.Orders.OrbitSigns

/-!
# Consequences of the two possible ratios for simultaneous reflections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {p q u v t w : ℂ} {h m : ℕ}

def delta (p q : ℂ) := p*conj q-q*conj p

def RatioOK (p q r : ℂ) : Prop := ‖r‖ = 1 ∧ r^2 = delta p q*r+1

theorem Sample.ratio (a : Sample T x y p q h) {i : ι}
    (hi : i ∈ double T x y p q) : RatioOK p q (y i / x i) := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hx,hy⟩ := a.units i hi
  refine ⟨by rw [norm_div,hx,hy,div_one],?_⟩
  have h := paired_xy (a.eqn i hi) ((rel_iff
    (by rw [norm_neg,hx]) (by rw [norm_neg,hy]) a.off a.off').mpr he)
  unfold delta
  field_simp [unit_ne hx]
  linear_combination -h

theorem RatioOK.bounded (ht : RatioOK p q t) : ‖delta p q‖ ≤ 2 := by
  have he : delta p q*t = t^2-1 := by linear_combination -ht.2
  have h := norm_sub_le (t^2) 1
  rw [←he,norm_mul,norm_pow,ht.1,norm_one] at h
  linarith

theorem RatioOK.separate (ht : RatioOK p q t) (hw : RatioOK p q w) (hne : t ≠ w) :
    t+w = delta p q ∧ t*w = -1 ∧ ‖delta p q‖ < 2 := by
  have hd : t+w = delta p q := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ht.2-hw.2
  have hp : t*w = -1 := by linear_combination t*hd-ht.2
  refine ⟨hd,hp,?_⟩
  have hn : 0 < ‖t-w‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have h := parallelogram_law_with_norm ℝ t w
  rw [hd,ht.1,hw.1] at h
  nlinarith

open DoubleFan Grid

theorem Sample.same_ratio (a : Sample T x y p q h) {r : ℂ}
    (hr : ∀ i ∈ T, y i / x i = r) : T.card ≤ 2 := by
  by_contra! hc
  have hr' (i) (hi : i ∈ T) : y i = r*x i := by
    exact (div_eq_iff (unit_ne (a.units i hi).1)).mp (hr i hi)
  have he (i) (hi : i ∈ T) : Eqn p q 1 1 r (x i) :=
    fan_eqn (unit_ne (a.units i hi).1) (by rw [one_mul,(a.units i hi).1])
      (by rw [one_mul,(a.units i hi).2]) a.off a.off' (by simpa using a.fans i hi) (hr' i hi)
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hc
  obtain ⟨_,hb,hd⟩ := quadratic_vanish (fun h => hij (a.fst hi hj h))
    (fun h => hik (a.fst hi hk h)) (fun h => hjk (a.fst hj hk h)) (he i hi) (he j hj) (he k hk)
  have hn := mt sq_eq_sq_iff_eq_or_eq_neg.mpr a.ne
  exact not_identical a.off' (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) hb hd
    (by rw [←hr i hi,norm_div,(a.units i hi).1,(a.units i hi).2,div_one])

theorem Sample.wide (a : Sample T x y p q h) (hi : Distinct T x p)
    (hd : 2 < ‖delta p q‖) : T.card ≤ 50 := by
  have h : double T x y p q = ∅ := by
    ext i
    exact iff_of_false (fun he => hd.not_ge (a.ratio he).bounded) (notMem_empty _)
  apply a.limit (d := 2)
  simpa [h] using split_reflections hi y q

theorem Sample.paired (a : Sample T x y p q h) (hi : Distinct T x p) (hc : 52 < T.card) :
    ∃ i ∈ double T x y p q, ∃ j ∈ double T x y p q,
      (y i / x i)*(y j / x j) = -1 ∧ ‖delta p q‖ < 2 := by
  let C := double T x y p q
  have hC : 2 < C.card := by
    have h := a.limit (split_reflections hi y q)
    unfold C
    omega
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < C.card by omega)
  have h : ∃ j ∈ C, y i / x i ≠ y j / x j := by
    by_contra! hl
    exact hC.not_ge ((a.sub (show C ⊆ T from filter_subset ..)).same_ratio
      (fun j hj => (hl j hj).symm))
  obtain ⟨j,hj,he⟩ := h
  exact ⟨i,hi',j,hj,((a.ratio hi').separate (a.ratio hj) he).2⟩

end Torsion

end Directions
