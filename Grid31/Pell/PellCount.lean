/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellResidue

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

variable {α : Type*} {H : ℕ} {D n M : ℤ} {S : Finset α}

/-- The norm map is evaluated on a finite family with no repeated pair. -/
structure Family (S : Finset α) (x y : α → ℤ) (D M : ℤ) (H : ℕ) : Prop where
  norm : ∀ i ∈ S, (x i)^2-D*(y i)^2=M
  size : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H
  unique : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → i = j

variable {x y : α → ℤ}

theorem Family.primitive_bound (F : Family S x y D n H)
    (hD : Squarefree D) (hM : M ≠ 0) (hd : n ∣ M)
    (h : ∀ i ∈ S, IsCoprime (x i) (y i)) :
    S.card ≤ M.natAbs.divisors.card * (bands H).card^2 := by
  rcases S.eq_empty_or_nonempty with hs|⟨k,hk⟩
  · simp [hs]
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero hM hd
  let f := fun i => (tag (x k) (y k) n (x i) (y i),band (x i),band (y i))
  suffices S.card ≤ (M.natAbs.divisors ×ˢ (bands H ×ˢ bands H)).card by
    rwa [card_product,card_product,← sq] at this
  apply card_le_card_of_injOn f
  · intro i hi
    have h₁ := F.size i hi
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp
      ((Int.gcd_dvd_right _ n).trans hd),Int.natAbs_ne_zero.mpr hM⟩,
      mem_product.mpr ⟨mem_bands h₁.1,mem_bands h₁.2⟩⟩
  intro i hi j hj he
  obtain ⟨he₁,he₂,he₃⟩ := (show _ ∧ _ ∧ _ from by simpa only [f, Prod.mk.injEq] using he)
  have hc := same_tag hn hD (F.norm k hk) (h k hk) (F.norm i hi) (h i hi) (F.norm j hj) he₁
  exact (separated hn hD.ne_zero (F.norm i hi) (F.norm j hj) hc he₂ he₃).elim
    (F.unique i hi j hj)

def content (x y : α → ℤ) (i : α) := Int.gcd (x i) (y i)

theorem Family.content_sq (F : Family S x y D M H) (i : α) (hi : i ∈ S) :
    (content x y i : ℤ)^2 ∣ M := by
  rw [← F.norm i hi]
  exact dvd_sub (pow_dvd_pow_of_dvd (Int.gcd_dvd_left _ _) 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.gcd_dvd_right _ _) 2) _)

theorem Family.divide (F : Family S x y D M H) (g : ℕ) (he : M = (g:ℤ)^2*n)
    (hg : (g:ℤ) ≠ 0) :
    Family (S.filter (fun i => content x y i = g)) (fun i => x i / g)
      (fun i => y i / g) D n H := by
  have hx (i : α) (hi : content x y i = g) : (g:ℤ)*(x i/g) = x i :=
    Int.mul_ediv_cancel' (by rw [← hi]; exact Int.gcd_dvd_left _ _)
  have hy (i : α) (hi : content x y i = g) : (g:ℤ)*(y i/g) = y i :=
    Int.mul_ediv_cancel' (by rw [← hi]; exact Int.gcd_dvd_right _ _)
  constructor
  · intro i hi
    obtain ⟨hs,hg'⟩ := mem_filter.mp hi
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    calc
      _ = ((g:ℤ)*(x i/g))^2-D*((g:ℤ)*(y i/g))^2 := by ring
      _ = _ := by rw [hx i hg',hy i hg',F.norm i hs,he]
  · intro i hi
    have hh := F.size i (mem_filter.mp hi).1
    exact ⟨(Int.natAbs_ediv_le_natAbs _ _).trans hh.1,
      (Int.natAbs_ediv_le_natAbs _ _).trans hh.2⟩
  intro i hi j hj h₁ h₂
  obtain ⟨hi,he'⟩ := mem_filter.mp hi
  obtain ⟨hj,hf'⟩ := mem_filter.mp hj
  apply F.unique i hi j hj
  · simpa only [hx i he',hx j hf'] using congrArg ((g:ℤ) * ·) h₁
  · simpa only [hy i he',hy j hf'] using congrArg ((g:ℤ) * ·) h₂

/-- Count all solutions without a primitivity condition, using two divisors
of the original norm and two logarithmic coordinates. -/
theorem Family.bound (F : Family S x y D M H) (hD : Squarefree D) (hM : M ≠ 0) :
    S.card ≤ M.natAbs.divisors.card^2 * (bands H).card^2 := by
  have hmem (i : α) (hi : i ∈ S) : content x y i ∈ M.natAbs.divisors := by
    have he := F.content_sq i hi
    rw [sq] at he
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ((dvd_mul_right _ _).trans he),
      Int.natAbs_ne_zero.mpr hM⟩
  rw [sq, mul_assoc,mul_comm M.natAbs.divisors.card]
  apply card_le_mul_card_image_of_maps_to hmem
  intro g _
  rcases (S.filter (fun i => content x y i = g)).eq_empty_or_nonempty with hs|⟨i,hi⟩
  · simp [hs]
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  have he := F.content_sq i hi
  rw [hg] at he
  obtain ⟨n,hn⟩ := he
  have hd : n ∣ M := hn.symm ▸ dvd_mul_left _ _
  have hgg : (g:ℤ) ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at hn; contradiction
  apply (F.divide g hn hgg).primitive_bound hD hM hd
  intro j hj
  have hj' := (mem_filter.mp hj).2
  rw [Int.isCoprime_iff_gcd_eq_one,← hj']
  apply Int.gcd_ediv_gcd_ediv_gcd
  change 0 < content x y j
  rw [hj']
  omega

end Pell

end Directions.Grid
