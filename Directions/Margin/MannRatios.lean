module

public import Directions.Margin.MannSigns

/-!
# Finitely many quotients for a short dependence
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

open Matrix
variable {F : ι → α → ℂ} {R : Fin n → ι} {J : Fin n → α} {d e : α} {i : ι}


def capacity (d : ℕ) := d.factorial^2 * primorial d.factorial

def quotients (X : Finset ℂ) (k : ℕ) :=
  (X ×ˢ X ×ˢ roots k).image fun t => t.1/t.2.1*t.2.2

theorem quotients_size (X : Finset ℂ) (hk : 0<k) :
    (quotients X k).card ≤ X.card^2*k := by
  apply card_image_le.trans
  rw [card_product,card_product,card_roots hk]
  exact le_of_eq (by ring)

theorem put {X : Finset ℂ} (hu : u∈X) (hv : v∈X) (hu₀ : u≠0) (hv₀ : v≠0)
    (hy : y≠0) (he : x*u/(y*v) ∈ roots k) :
    x/y ∈ quotients X k := by
  exact mem_image.mpr ⟨(v,u,x*u/(y*v)),mem_product.mpr
    ⟨hv,mem_product.mpr ⟨hu,he⟩⟩,by dsimp; field_simp⟩

theorem product (hh : 0<h) (hf : ∀ i∈S, f i ∈ roots h) : ∏ i ∈ S, f i ∈ roots h := by
  rw [mem_roots hh]
  rw [← Finset.prod_pow]
  exact prod_eq_one fun i hi => (mem_roots hh).mp (hf i hi)

theorem perm_size (h : n+1 ≤ k) : (univ : Finset (Perm n)).card ≤ k.factorial := by
  unfold Perm
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  exact Nat.factorial_le h

theorem cardinality (w : Perm n → ℂ) (h : n+1 ≤ k) :
    (quotients (univ.image w) (primorial k.factorial)).card ≤ capacity k := by
  refine (quotients_size _ (primorial_pos _)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_image_le.trans (perm_size h)) 2)

end Mann

end Directions
