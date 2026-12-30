module

public import Addenda.Limits.LoomBundles

/-!
Star selections have a canonical representation as directed edges.
Their total mass is unchanged when the blocks are subdivided.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P : Finset ℂ} {D n L q b k a i j K M r t s C : ℕ}
    {x y z u v : ℂ} {A B : ℕ → ℂ → Finset ℂ} {E : Finset (ℂ × ℂ)} {e : ℂ × ℂ}

def flags (P : Finset ℂ) (K : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  (P ×ˢ P).filter fun e => e.2 ∈ A (groupOf P K e) e.1

theorem group_star_bound (hp : Regular P) (hk : 0 < K) (hm : (lines P).card ≤ a*K)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : groupOf P K (x,y) < a := by
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hne) with h|h
  · exact group_bound hp hk hm (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
  have hg : groupOf P K (x,y)=groupOf P K (y,x) := by
    unfold groupOf
    rw [tick_symm P x y]
  rw [hg]
  exact group_bound hp hk hm (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,h⟩)

theorem flags_count (hp : Regular P) (hk : 0 < K) (hm : (lines P).card ≤ a*K)
    (h : Substars P K A) : (flags P K A).card = selections P a A := by
  let S := flags P K A
  have hs : Set.MapsTo (Prod.fst : ℂ × ℂ → ℂ) ↑S ↑P := fun e he => (mem_product.mp (mem_filter.mp he).1).1
  rw [card_eq_sum_card_fiberwise hs,selections,sum_comm (s:=range a)]
  apply sum_congr rfl
  intro x hx
  let U := S.filter fun e => e.1=x
  have hu (e : ℂ × ℂ) (he : e ∈ U) : e.1=x ∧ e.2 ∈ A (groupOf P K e) e.1 := by
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact ⟨hx,(mem_filter.mp he).2⟩
  have hm' : Set.MapsTo (groupOf P K) ↑U ↑(range a) := by
    intro e he
    obtain ⟨h₁,h₂⟩ := hu _ he
    have he₁ : e.1 ∈ P := h₁.symm ▸ hx
    exact mem_range.mpr (group_star_bound hp hk hm he₁ (h.sub he₁ h₂)
      (mem_filter.mp (h _ _ he₁ h₂)).2.1)
  rw [card_eq_sum_card_fiberwise hm']
  apply sum_congr rfl
  intro b _
  apply card_bij (fun e _ => e.2)
  · intro e he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := hu _ he
    rwa [h₁,hb] at h₂
  · intro e he f hf h
    exact Prod.ext ((hu _ (mem_filter.mp he).1).1.trans
      (hu _ (mem_filter.mp hf).1).1.symm) h
  intro y hy
  have hg : groupOf P K (x,y)=b := (mem_filter.mp (h _ _ hx hy)).2.2
  refine ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,h.sub hx hy⟩,?_⟩,rfl⟩,hg⟩,rfl⟩
  rw [hg]
  exact hy

def subdivide (P : Finset ℂ) (L M : ℕ) (A : ℕ → ℂ → Finset ℂ) (j : ℕ) (x : ℂ) :=
  star P L j x ∩ A (j/M) x

theorem division (P : Finset ℂ) (L M : ℕ) (e : ℂ × ℂ) :
    groupOf P L e/M=groupOf P (L*M) e := Nat.div_div_eq_div_mul ..

theorem flags_refined (h : Substars P (L*M) A) :
    flags P L (subdivide P L M A)=flags P (L*M) A := by
  ext e
  rw [flags,flags,mem_filter,mem_filter,subdivide,mem_inter,division]
  refine ⟨fun he => ⟨he.1,he.2.2⟩,?_⟩
  rintro ⟨he,hy⟩
  obtain ⟨hx,hy₀⟩ := mem_product.mp he
  exact ⟨he,mem_filter.mpr ⟨hy₀,(mem_filter.mp (h _ _ hx hy)).2.1,rfl⟩,hy⟩

theorem subdivision (hp : Regular P) (hk : 0 < L) (hm : 0 < M)
    (hn : L*M ≤ P.card) (hd : (lines P).card ≤ D*P.card)
    (h : Substars P (L*M) A) :
    selections P (periods P.card D L) (subdivide P L M A) =
      selections P (periods P.card D (L*M)) A := by
  have h₁ := period_range hk ((Nat.le_mul_of_pos_right L hm).trans hn) D
  have h₂ := period_range (Nat.mul_pos hk hm) hn D
  have h' : Substars P L (subdivide P L M A) := fun _ _ _ => inter_subset_left
  rw [←flags_count hp hk (hd.trans h₁.1) h',←flags_count hp (Nat.mul_pos hk hm) (hd.trans h₂.1) h,
    flags_refined h]

def Isolated (P : Finset ℂ) (K : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  ∀ b, ∀ x ∈ P, (localEdges P K b (A b x)).card = 0

theorem seams_zero (h : Isolated P K A) (a : ℕ) : seams P K a A = 0 := by
  exact sum_eq_zero fun b _ => sum_eq_zero (h b)

theorem isolated_bound (hd : 2 ≤ D) (hr : 0 < r) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*M ≤ P.card → ∀ A, Substars P (L*M) A →
      Isolated P L (subdivide P L M A) →
      r*selections P (periods P.card D (L*M)) A < P.card^2 := by
  obtain ⟨L,N,hl,hu⟩ := star_density hd hr
  refine ⟨L,N,hl,?_⟩
  intro P hp hn hm he M hM hsize A h h₀
  have h₁ := hu P hp hn hm he 1 (by decide)
  rw [mul_one] at h₁
  have h₂ := (Nat.le_mul_of_pos_right L hM).trans hsize
  have hs : Substars P L (subdivide P L M A) := fun _ _ _ => inter_subset_left
  rw [←subdivision hp hl hM hsize hm h]
  by_contra! hh
  have h₃ := h₁ h₂ _ hs hh
  rw [seams_zero h₀,mul_zero] at h₃
  exact (Nat.mul_pos hl (pow_pos (hl.trans_le h₂) 2)).not_ge h₃


end Directions.Wiring.Sectors
