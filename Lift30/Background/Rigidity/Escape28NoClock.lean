module

public import Lift30.Background.Rigidity.Escape28Independent

/-!
# A dispersed infinite trajectory family cannot keep an integer clock
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology

namespace Directions.BandGap.Escape28.Clock

variable {x y : ℕ → ℝ} {a b : ℕ → ℚ} {T A : Finset ℕ} {N : ℕ} {δ B : ℝ}

def smallSet (Q : ℕ) : Finset ℝ :=
  (Icc (-(Q:ℤ)) (Q:ℤ) ×ˢ Icc 1 Q).image (fun p => ((p.1:ℝ)/p.2))

theorem small_mem {q : ℚ} {Q : ℕ} (h : size q ≤ Q) : (q:ℝ) ∈ smallSet Q := by
  obtain ⟨hd,hn⟩ := max_le_iff.mp h
  refine mem_image.mpr ⟨(q.num,q.den),mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,
    (Rat.cast_def q).symm⟩
  · dsimp; omega
  exact ⟨q.den_pos,hd⟩

theorem line_bound (h : Flow (fun i => a i) (fun i => b i))
    (hd : 0 < δ) (hs : A ⊆ range N) (ht : T ⊆ range N)
    (ha : ∀ i ∈ A, ∀ j ∈ T, δ ≤ |(a i:ℝ)-a j|)
    (hb : ∀ i, |(b i:ℝ)| ≤ B*(i+1:ℝ)) {C : ℕ} (hc : 2*B ≤ δ*C) (hB : 0 < B) :
    IntegerFrame (fun j : T => a j) (fun j : T => b j)
      (A.image fun i => (a i,b i)) (C*N) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have hn (j : T) : (a i:ℝ) ≠ a j := sub_ne_zero.mp (abs_pos.mp (hd.trans_le (ha _ hi _ j.property)))
  choose n he using fun j : T => h.lattice i j (hn j)
  refine ⟨fun j hu => hn j (congrArg _ hu),n,?_,?_⟩
  · intro j
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have hh : (b i:ℝ)-b j = (n j:ℝ)*((a i:ℝ)-a j) := he j
    linarith only [hh]
  intro j
  have hu (k : ℕ) (hk : k < N) : |(b k:ℝ)| ≤ B*N := by
    have hn : (k:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    exact (hb k).trans (mul_le_mul_of_nonneg_left hn hB.le)
  have he' : |(n j:ℝ)| * |(a i:ℝ)-a j| ≤ B*N+B*N := by
    rw [← abs_mul,← he j]
    exact (abs_sub ..).trans (add_le_add (hu _ (mem_range.mp (hs hi)))
      (hu _ (mem_range.mp (ht j.property))))
  have hh : |(n j:ℝ)| ≤ C*(N:ℝ) := by
    apply le_of_mul_le_mul_left _ hd
    have he₀ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) N)
    linarith only [he',he₀,mul_le_mul_of_nonneg_left (ha _ hi _ j.property) (abs_nonneg (n j:ℝ))]
  rw [← Int.cast_abs,← Nat.cast_natAbs] at hh
  exact_mod_cast hh

theorem no_rational (h : Flow (fun i => a i) (fun i => b i)) : False := by
  obtain ⟨T,ht,hreg⟩ := (h.regular 4).restrict
  have : Nonempty T := ht.to_subtype
  obtain ⟨C,hC⟩ := hreg.integer_count
  obtain ⟨δ,hd,ha⟩ := h.spread (T.image fun i => (a i:ℝ))
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨D,hD⟩ := exists_nat_gt (2*B/δ)
  let Q := 2*(C*D)+1
  obtain ⟨ε,he,hq⟩ := h.spread (smallSet Q)
  obtain ⟨N,⟨h₁,h₂⟩,hn⟩ := ((ha.and hq).and (eventually_gt_atTop (T.sup id))).exists
  obtain ⟨A,hA,hnA,ha'⟩ := h₁
  obtain ⟨Z,hZ,hnZ,hz⟩ := h₂
  have ht' : T ⊆ range N := fun i hi =>
    mem_range.mpr (lt_of_le_of_lt (show i ≤ T.sup id from le_sup (f := id) hi) hn)
  let P := (A ∩ Z).image fun i => (a i,b i)
  have hP : IntegerFrame (fun j : T => a j.val) (fun j : T => b j.val) P (D*N) :=
    line_bound h hd (inter_subset_left.trans hA) ht'
      (fun i hi j hj => ha' i (mem_inter.mp hi).1 _ (mem_image_of_mem _ hj))
      (fun i => (hb i).2) (by linarith only [(div_lt_iff₀ hd).mp hD]) hB
  have hl : P.filter (fun p => Q < size p.1) = P := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    by_contra! hle
    have hm := hz i (mem_inter.mp hi).2 _ (small_mem hle)
    simp only [sub_self,abs_zero] at hm
    exact he.not_ge hm
  have hsize : N ≤ 2*P.card := by
    have hh := card_le_card (union_subset hA hZ)
    rw [card_range] at hh
    have hne : Function.Injective (fun i => (a i,b i)) := by
      intro i j hij
      obtain ⟨hx,hy⟩ := Prod.mk.inj hij
      exact h.inj (by simp [hx,hy])
    unfold P
    rw [card_image_of_injective _ hne]
    have := card_union_add_card_inter A Z
    omega
  have hc := hC P _ Q hP
  rw [hl] at hc
  have hp : 0 < P.card := by omega
  unfold Q at hc
  linarith only [hc,Nat.mul_le_mul_left (C*D) hsize,hp]

theorem Flow.impossible (h : Flow x y) : False := by
  obtain ⟨a,b,hh⟩ := h.rational
  exact no_rational hh

end Directions.BandGap.Escape28.Clock
