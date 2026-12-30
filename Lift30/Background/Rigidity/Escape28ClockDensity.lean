module

public import Lift30.Background.Rigidity.Escape28Short

/-!
# Changing the angular aperture while keeping the occupancy threshold fixed
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {S T : Finset ℝ} {a η : ℝ} {B C D q n K M J : ℕ}

def sectors (a η : ℝ) := ⌊(2*a)/η⌋₊+1

theorem cover_region (hη : 0 < η)
    (hs : T ⊆ S) (hk : ∀ d ∈ T, (region S n η d).card ≤ K) (e : ℝ) (a : ℝ) :
    (region T n a e).card ≤ sectors a η*K := by
  let A := region T n a e
  let b (d : ℝ) := ⌊((n:ℝ)*(d-e)+a)/η⌋₊
  have hg (d) (hd : d ∈ A) :
      (b d:ℝ)*η ≤ (n:ℝ)*(d-e)+a ∧ (n:ℝ)*(d-e)+a < ((b d:ℝ)+1)*η ∧ b d < sectors a η := by
    have h := (mem_filter.mp hd).2
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul] at h
    obtain ⟨hl,hh⟩ := abs_le.mp h
    refine ⟨(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (by linarith) hη.le)),
      (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _),?_⟩
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have hm : Set.MapsTo b ↑A ↑(range (sectors a η)) :=
    fun d hd => mem_range.mpr (hg d hd).2.2
  have hf (j) (_ : j ∈ range (sectors a η)) : (A.filter fun d => b d = j).card ≤ K := by
    let U := A.filter fun d => b d = j
    change U.card ≤ K
    rcases U.eq_empty_or_nonempty with h|⟨d,hd⟩
    · simp [h]
    obtain ⟨hd,hb⟩ := mem_filter.mp hd
    apply le_trans _ (hk d (mem_filter.mp hd).1)
    apply card_le_card
    intro t ht
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hs (mem_filter.mp ht).1,?_⟩
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul]
    have hu := hg d hd
    have hv := hg t ht
    rw [hb] at hu
    rw [hc] at hv
    exact abs_le.mpr ⟨by linarith only [hu.2.1,hv.1],by linarith only [hu.1,hv.2.1]⟩
  change A.card ≤ _
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hf).trans_eq (by rw [sum_const,smul_eq_mul,card_range])

theorem region_sum (S T : Finset ℝ) (n : ℕ) (a : ℝ) :
    ∑ d ∈ T, (region S n a d).card = ∑ e ∈ S, (region T n a e).card := by
  unfold region
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro d _
  rw [abs_sub_comm]

def overflow (S : Finset ℝ) (n K J : ℕ) (a η : ℝ) :=
  S.filter fun d => (region S n η d).card ≤ K ∧ J < (region S n a d).card

theorem overflow_bound (hη : 0 < η) (hs : S.card ≤ D*n)
    (hj : 2*q*D*(sectors a η*K)+1 ≤ J) :
    2*q*(overflow S n K J a η).card ≤ n := by
  let U := overflow S n K J a η
  have hv : U ⊆ S := filter_subset ..
  have hu (d) (hd : d ∈ U) := (mem_filter.mp hd).2.1
  have hc : U.card*J ≤ S.card*(sectors a η*K) := by
    have ht : U.card*J ≤ ∑ d ∈ U, (region S n a d).card := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun _ hd => (mem_filter.mp hd).2.2.le
    rw [region_sum] at ht
    exact ht.trans ((sum_le_sum (fun e _ => cover_region hη hv hu e a)).trans_eq
      (by rw [sum_const,smul_eq_mul]))
  change 2*q*U.card ≤ n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < J by omega)
  calc
    _ = 2*q*(U.card*J) := by ring
    _ ≤ 2*q*(D*n*(sectors a η*K)) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hs))
    _ = n*(2*q*D*(sectors a η*K)) := by ring
    _ ≤ n*J := Nat.mul_le_mul_left _ (by omega)

theorem short_sparse (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q)
    (C K : ℕ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ P : Finset ℂ,
      Wiring.Regular P → Bounded P B → N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ E ⊆ Sectors.pairs P, (∀ e ∈ E, Tagged P B C K η e) → q*E.card < P.card^2 := by
  obtain ⟨a,_,h⟩ := spare_radius hd hb (show 0 < 2*q by positivity) C
  let J := 2*q*D*(sectors a η*K)+1
  obtain ⟨N,hN⟩ := h J
  refine ⟨N,fun P hp hP hn hm hc E hs he => ?_⟩
  let S := slopeSet P
  let U := overflow S P.card K J a η
  let A := E.filter fun e => angle e ∈ U
  have ha : A ⊆ E := filter_subset ..
  have hS : S.card ≤ D*P.card := by
    rw [card_lines] at hm
    exact card_image_le.trans hm
  have hg : 2*q*A.card ≤ P.card^2 := by
    have hi : A.card ≤ P.card*(U.image (rank S)).card :=
      bounded_ticks hp (ha.trans hs) fun _ ht => mem_image_of_mem _ (mem_filter.mp ht).2
    have hu : 2*q*U.card ≤ P.card := overflow_bound hη hS le_rfl
    apply (Nat.mul_le_mul_left (2*q) (hi.trans (Nat.mul_le_mul_left _ card_image_le))).trans
    linarith only [Nat.mul_le_mul_left P.card hu]
  have hj := hN P hp hP hn hm hc (E \ A) (sdiff_subset.trans hs)
  have hh : 2*q*(E \ A).card < P.card^2 := by
    apply hj
    intro e ht
    obtain ⟨ht,hu⟩ := mem_sdiff.mp ht
    obtain ⟨h₁,h₂,h₃⟩ := he e ht
    refine ⟨h₁,h₂,?_⟩
    by_contra! hJ
    obtain ⟨hm',hl⟩ := mem_filter.mp (hs ht)
    obtain ⟨hx,hy⟩ := mem_product.mp hm'
    exact hu (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨slope_mem hx hy hl,h₃,hJ⟩⟩)
  linarith only [hh,hg,congrArg (2*q*·) (card_sdiff_add_card_eq_card ha)]

end Directions.BandGap.Escape28.Clock
