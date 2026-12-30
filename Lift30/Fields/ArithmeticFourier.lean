/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticGrowth

/-!
# The autocorrelation identity on a finite cyclic group
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

def weight (A : Finset ℂ) (j : ℕ) : ℝ := Complex.normSq (∑ x∈A, x^j)

theorem weight_zero (A : Finset ℂ) : weight A 0 = (A.card:ℝ)^2 := by
  simp [weight,Complex.normSq_eq_norm_sq]

theorem correlation_term (ht : 0<t) (ha : A⊆roots t) (g : ℂ) (j : ℕ) :
    (weight A j:ℂ) * (g^j) = ∑ x∈A, ∑ y∈A, (g*x/y)^j := by
  rw [weight,←Complex.mul_conj,map_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [map_pow,←inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ht (ha hy))),
    div_pow,mul_pow,inv_pow,div_eq_mul_inv]
  ring

theorem roots_sum (ht : 0<t) (hg : g∈roots t) (hx : x∈roots t) (hy : y∈roots t) :
    (∑ j∈range t, (g*x/y)^j) = if g*x=y then (t:ℂ) else 0 := by
  have hn := unit_ne (roots_unit ht hy)
  split
  next e => simp [e,div_self hn]
  next e =>
    rw [geom_sum_eq (by rwa [Ne,div_eq_one_iff_eq hn] : g*x/y≠1),div_pow,mul_pow,
      (mem_roots ht).mp hg,(mem_roots ht).mp hx,(mem_roots ht).mp hy]
    simp

theorem correlation (ht : 0<t) (ha : A⊆roots t) (hg : g∈roots t) :
    (∑ j∈range t, weight A j * (g^j).re) =
      (t:ℝ) * (A.filter fun x => g*x∈A).card := by
  have he : (∑ j∈range t, (weight A j:ℂ) * (g^j)) =
      (t:ℂ) * (A.filter fun x => g*x∈A).card := by
    simp_rw [correlation_term ht ha]
    rw [sum_comm]
    calc
      _ = ∑ x∈A, if g*x∈A then (t:ℂ) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_comm]
        calc
          _ = ∑ y∈A, if g*x=y then (t:ℂ) else 0 :=
            sum_congr rfl fun _ hy => roots_sum ht hg (ha hx) (ha hy)
          _ = _ := sum_ite_eq _ _ (fun _ => (t:ℂ))
      _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simpa [Complex.re_sum,Complex.mul_re] using congrArg Complex.re he

theorem mass (ht : 0<t) (ha : A⊆roots t) :
    (∑ j∈range t, weight A j) = (t:ℝ) * A.card := by
  simpa using correlation ht ha (g:=1) (by simp [mem_roots ht])

theorem overlap (h1 : 1∈Q) (hg : g∈Q) (hn : g≠0)
    (hb : 256*(A*Q).card≤257*A.card) :
    255*A.card≤256*(A.filter fun x => g*x∈A).card := by
  let L := A.image (g*·)
  have hl : L.card=A.card := card_image_of_injOn (mul_right_injective₀ hn).injOn
  have hs : L ∪ A ⊆ A*Q := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [mul_comm g x]
      exact mul_mem_mul hx hg
    simpa using mul_mem_mul h h1
  have hi : L ∩ A ⊆ (A.filter fun x => g*x∈A).image (g*·) := by
    intro y hy
    obtain ⟨hl',ha⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,ha⟩)
  have hh := (card_le_card hi).trans card_image_le
  have hu := card_union_add_card_inter L A
  have hu' := card_le_card hs
  omega

theorem loss (ht : 0<t) (ha : A⊆roots t) (hq : Q⊆roots t) (h1 : 1∈Q)
    (hb : 256*(A*Q).card≤257*A.card) (hg : g∈Q) :
    256*(∑ j∈range t, weight A j * (1-(g^j).re)) ≤ (t:ℝ) * A.card := by
  simp_rw [mul_sub,mul_one]
  rw [sum_sub_distrib,mass ht ha,correlation ht ha (hq hg)]
  have he : 255*(A.card:ℝ)≤256*((A.filter fun x => g*x∈A).card:ℝ) := by
    exact_mod_cast overlap h1 hg (unit_ne (roots_unit ht (hq hg))) hb
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) t)]

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
