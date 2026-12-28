module

public import Directions.NearMinimum.DilationLight

/-!
# A fifth-power inequality for the energy of normalized differences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

def rare (P : Finset ℂ) (s : ℂ → ℝ) (m : ℕ) := P.filter fun p => freq P s (s p) ≤ m
def common (P : Finset ℂ) (s : ℂ → ℝ) (m : ℕ) := P.filter fun p => ¬freq P s (s p) ≤ m

theorem rare_bound (P : Finset ℂ) (s : ℂ → ℝ) (m : ℕ) : Bounded s (rare P s m) m := by
  intro t
  by_cases h : freq P s t ≤ m
  · exact (card_le_card (filter_subset_filter _ (show rare P s m ⊆ P from filter_subset ..))).trans h
  have hz : (rare P s m).filter (fun x => s x=t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact h (hx' ▸ (mem_filter.mp hx).2)
  unfold freq
  rw [hz,card_empty]
  omega

theorem common_size (P : Finset ℂ) (s : ℂ → ℝ) (m : ℕ) :
    ((common P s m).image s).card*(m+1) ≤ P.card := by
  have ha := freq_sum (D:=P) (g:=s) (C:=P.image s) (fun _ h => mem_image_of_mem _ h)
  rw [←smul_eq_mul,←sum_const]
  apply le_trans _ ((sum_le_sum_of_subset (f:=freq P s) (image_mono s
    (show common P s m ⊆ P from filter_subset ..))).trans ha.le)
  apply sum_le_sum
  intro x h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact lt_of_not_ge (mem_filter.mp hy).2

theorem split_work (P S : Finset ℂ) (s : ℂ → ℝ) (m : ℕ) :
    work P S s ≤ 2*(work P (rare S s m) s + work P (common S s m) s) := by
  have ht := split (S ×ˢ P) (fun i => freq S s (s i.1) ≤ m) (view s)
  apply ht.trans
  apply Nat.mul_le_mul_left
  refine Nat.add_le_add (energy_sub ?_ _) (energy_sub ?_ _)
  · intro x hx
    obtain ⟨hp,he⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,he⟩,(mem_product.mp hp).2⟩
  intro x hx
  obtain ⟨hp,he⟩ := mem_filter.mp hx
  exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,he⟩,(mem_product.mp hp).2⟩

theorem balance {e d : ℕ} (hp : 0<c)
    (hm : m=4*r*N/c) (hd : d*(m+1) ≤ r*N) (hs : c ≤ 2*(e+d))
    (he : e^4 ≤ 64*r^5*n^6*m) : c^5 ≤ 65536*r^6*n^6*N := by
  have h₁ : 4*r*N < (m+1)*c := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have h₂ : m*c ≤ 4*r*N := by rw [hm];exact Nat.div_mul_le_self ..
  have h₃ : 4*d ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<m+1 by omega)
    linarith only [h₁,hd]
  have hl : c ≤ 4*e := by omega
  linarith only [Nat.mul_le_mul_right c (Nat.pow_le_pow_left hl 4),Nat.mul_le_mul_right c he,
    Nat.mul_le_mul_left (r^5*n^6) h₂]

end Dilations

end Directions
