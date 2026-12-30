module

public import Addenda.Configurations.TightFrame

/-!
# Every occupied fiber has full mass, every isolated fiber has zero projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Tight

open scoped Classical
open Gauge Parcel Atlas Spectrum
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {o p q r₁ r₂ : ι}
variable {f : ℂ → ℂ}

abbrev lane (S : Finset ι) (x y : ι → ℂ) (d : ℂ) (i : ι) :=
  row S x y d (height x y d i)

theorem self (hi : i∈S) (x y : ι → ℂ) (d : ℂ) : i∈lane S x y d i :=
  row_mem.mpr ⟨hi,rfl⟩

theorem Exact.balance (h : Exact S x y M) (ho : Ortho S u v)
    (hf : parallelFrame x y u v f) (hd : d∈dirs S x y) (hi : i∈S) :
    (normSq (f d)+1)*bill (lane S x y d i) u v =
      2*(M d:ℝ)*power (lane S x y d i) (proj u v (f d)) := by
  have h₁ := h.direction ho hf hd
  have he (t) (_ : t∈S.image (height x y d)) :=
    row_bound h.chart hf.2.2.1 (hf.2.2.2 d) (h.cap d hd t)
  have hs : (∑ t∈S.image (height x y d), power (row S x y d t) (proj u v (f d))) =
      power S (proj u v (f d)) := row_sum S x y d _
  apply (sum_eq_sum_iff_of_le he).mp _ _ (mem_image_of_mem _ hi)
  rw [← mul_sum,← mul_sum,hs,ho.proj_power,h₁,mul_comm]

theorem Exact.idle (h : Exact S x y M) (ho : Ortho S u v)
    (hf : parallelFrame x y u v f) (hd : d∈dirs S x y) (hi : i∈S)
    (hn : ¬holds (lane S x y d i) x) : proj u v (f d) i = 0 := by
  have he := h.balance ho hf hd hi
  rw [bill_const h.chart (row_sub ..) hf.2.2.1 hn,mul_zero] at he
  have hm := h.cap.two hd
  have hp : 0 < 2*(M d:ℝ) := by positivity
  exact power_zero ((mul_eq_zero.mp he.symm).resolve_left hp.ne') (self hi _ _ _)

theorem bill_pos (hf : parallelFrame x y u v f) (hh : holds A x) : 0 < bill A u v := by
  obtain ⟨i,hi,j,hj,hij⟩ := hh
  have hn : u i-u j≠0 := sub_ne_zero.mpr (mt (hf.1 i j).mp hij)
  have ht : 0 < normSq (u i-u j) :=
    (normSq_nonneg _).lt_of_ne (Ne.symm (mt normSq_eq_zero.mp hn))
  have hu (i j : ι) : 0 ≤ lengthSq u v i j :=
    add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  exact sum_pos' (fun a _ => sum_nonneg (fun b _ => hu a b))
    ⟨i,hi,sum_pos' (fun b _ => hu i b) ⟨j,hj,add_pos_of_pos_of_nonneg ht (normSq_nonneg _)⟩⟩

theorem Exact.full (h : Exact S x y M) (hd : d∈dirs S x y) (hi : i∈S)
    (hh : holds (lane S x y d i) x) : (lane S x y d i).card = M d := by
  obtain ⟨u,v,f,ho,hf⟩ := normalize h.chart
  have he := h.balance ho hf hd hi
  have hp := mul_pos (add_pos_of_nonneg_of_pos (normSq_nonneg (f d)) zero_lt_one)
    (bill_pos hf hh)
  rw [he] at hp
  let A := lane S x y d i
  have ht : 0 < power A (proj u v (f d)) :=
    pos_of_mul_pos_right hp (by positivity)
  have hs : ∀ k∈A, ∀ l∈A, along u v (f d) k l :=
    fun k hk l hl => hf.2.2.2 _ _ _ (row_along hk hl)
  rw [bill_proj hs] at he
  have h₁ := scatter_le A (proj u v (f d))
  rw [he] at h₁
  apply le_antisymm (h.cap d hd _ hh)
  exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_left
    (le_of_mul_le_mul_right h₁ ht) (by norm_num))

theorem diff_proj (hf : parallelFrame x y u v f)
    (hd : along x y d i j) (a : ℂ) :
    proj u v (f a) i - proj u v (f a) j = (conj (f a)*f d+1)*(u i-u j) := by
  have h := hf.2.2.2 d i j hd
  unfold along at h
  unfold proj
  linear_combination conj (f a)*h

theorem proj_sep (hf : parallelFrame x y u v f)
    (hd : along x y d i j) (he : proj u v (f d) i = proj u v (f d) j) :
    x i=x j := by
  have ht := diff_proj hf hd d
  rw [he,sub_self,mul_comm (conj (f d)),mul_conj] at ht
  have hu : (↑(normSq (f d))+1:ℂ)≠0 := by
    rw [←ofReal_one,←ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (normSq_nonneg _) zero_lt_one).ne'
  exact (hf.1 _ _).mp (sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hu))

end Tight

end Directions
