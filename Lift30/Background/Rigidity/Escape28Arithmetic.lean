module

public import Lift30.Background.Rigidity.Escape28HeightCount

/-!
# A finite fourth-moment bound for integer families of crossing times

The relevant integer times are those from each target point to the fixed
anchors. There is no separation or arithmetic assumption on target-target
directions. In particular repeated horizontal coordinates are permitted.
-/

@[expose] public section
noncomputable section

open Finset

namespace Directions.BandGap.Escape28.Clock

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℚ}
variable {P : Finset (ℚ × ℚ)} {x : ℚ} {h R C : ℕ}

def IntegerFrame (a b : ι → ℚ) (P : Finset (ℚ × ℚ)) (R : ℕ) : Prop :=
  ∀ p ∈ P, (∀ i, p.1 ≠ a i) ∧ ∃ n : ι → ℤ, System a b (fun i => n i) p.1 p.2 (-1) ∧
    ∀ i, (n i).natAbs ≤ R

def Control (a b : ι → ℚ) (C : ℕ) :=
  ∀ (n : ι → ℤ) (x u v : ℚ) (R : ℕ),
    System a b (fun i => n i) x u v → u ≠ 0 ∨ v ≠ 0 →
    (∀ i, (n i).natAbs ≤ R) → size x^4 ≤ C*R

omit [Fintype ι] [Nonempty ι] in
theorem IntegerFrame.subset {T : Finset (ℚ × ℚ)} (hP : IntegerFrame a b P R) (h : T ⊆ P) :
    IntegerFrame a b T R := fun _ hp => hP _ (h hp)

theorem Control.fiber (hc : Control a b C) (hP : IntegerFrame a b P R)
    (hx : ∀ p ∈ P, p.1 = x) : size x^4 * P.card ≤ 3*C*R := by
  classical
  obtain ⟨j,_,hj⟩ := univ.exists_min_image (fun i => |x-a i|) univ_nonempty
  choose! n hn hR using fun p hp => (hP p hp).2
  have he (p : ℚ × ℚ) (hp : p ∈ P) : System a b (fun i => (n p i:ℚ)) x p.2 (-1) := by
    rw [← hx p hp]
    exact hn p hp
  refine packing P (fun p => n p j) (fun p hp => hR p hp j)
    (fun p hp => hc _ _ _ _ _ (he p hp) (Or.inr (by norm_num)) (hR _ hp)) ?_
  intro p hp q hq hpq
  have hu : p.2-q.2 ≠ 0 := sub_ne_zero.mpr fun h => hpq
    (Prod.ext ((hx p hp).trans (hx q hq).symm) h)
  have hd : System a b (fun i => (↑(n p i-n q i):ℚ)) x (p.2-q.2) 0 := by
    intro i
    simpa only [Int.cast_sub,Pi.sub_apply] using (he p hp).diff (he q hq) i
  refine hc _ _ _ _ _ hd (Or.inl hu) (fun i => ?_)
  have hi : 0 < |x-a i| := abs_pos.mpr (sub_ne_zero.mpr (by rw [← hx _ hp]; exact (hP _ hp).1 i))
  have hh : |(↑(n p i-n q i):ℚ)| ≤ |(↑(n p j-n q j):ℚ)| := by
    apply le_of_mul_le_mul_left _ hi
    apply le_trans _ (mul_le_mul_of_nonneg_right (hj i (mem_univ i)) (abs_nonneg _))
    rw [← abs_mul,← abs_mul,hd i,hd j,zero_mul,zero_mul]
  simpa only [← Int.cast_abs,← Nat.cast_natAbs,Nat.cast_le] using hh

theorem Control.at_size (hc : Control a b C) (hP : IntegerFrame a b P R)
    (hx : ∀ p ∈ P, size p.1 = h) :
    h*(h-1)*P.card ≤ 9*C*R := by
  let V := P.image Prod.fst
  have hv (x : ℚ) (hx' : x ∈ V) : size x = h := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
    exact hx _ hp
  have he : h^4*P.card ≤ (3*h^2)*(3*C*R) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := V)
      (fun p hp => mem_image_of_mem _ hp),mul_sum]
    apply le_trans (b := ∑ _x ∈ V, 3*C*R)
    · apply sum_le_sum
      intro x hx'
      rw [← hv x hx']
      exact hc.fiber (hP.subset (filter_subset ..)) (fun _ hp => (mem_filter.mp hp).2)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (few_small V (fun x hx' => (hv _ hx').le))
  by_cases hh : h = 0
  · simp [hh]
  apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
  apply le_trans _ (he.trans_eq (by ring))
  calc
    _ ≤ h^2*(h*h*P.card) := by gcongr; exact Nat.sub_le h 1
    _ = _ := by ring

/-- All but O(R/Q) targets lie on the fixed finite collection of vertical
lines whose reduced coordinates have height at most Q. -/
theorem Regular.integer_count (hr : Regular a b 4) :
    ∃ C : ℕ, ∀ (P : Finset (ℚ × ℚ)) (R Q : ℕ), IntegerFrame a b P R →
      Q * (P.filter (fun p => Q < size p.1)).card ≤ C*R := by
  obtain ⟨C,hc⟩ : ∃ C : ℕ, Control a b C := hr.size_bound (d := 3)
  refine ⟨9*C,fun P R Q hP => ?_⟩
  let U := P.filter fun p => Q < size p.1
  let t := U.sup (fun p => size p.1)
  let f := fun h => (U.filter fun p => size p.1 = h).card
  have hh (h : ℕ) : h*(h-1)*f h ≤ 9*C*R := by
    apply hc.at_size (hP.subset (Subset.trans (filter_subset ..) (filter_subset ..)))
    exact fun _ hp => (mem_filter.mp hp).2
  have he : U.card = ∑ h ∈ Ico (Q+1) (Q+1+t), f h := by
    unfold f
    apply card_eq_sum_card_fiberwise (f := fun p : ℚ × ℚ => size p.1)
    intro p hp
    have hu : size p.1 ≤ t := Finset.le_sup (f := fun p : ℚ × ℚ => size p.1) hp
    have hl := (mem_filter.mp hp).2
    rw [mem_coe,mem_Ico]
    dsimp only
    omega
  change Q * U.card ≤ _
  rw [he]
  exact telescope f _ hh Q t

end Directions.BandGap.Escape28.Clock
