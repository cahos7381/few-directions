module

public import Addenda.Counting.SpectrumTransfer

/-!
# Affine recovery from edge ratios with arbitrary missing directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

/-- Ratios of parallel edges need be specified only in the retained classes. -/
def retains (S : Finset ι) (x y z : ι → ℂ) (D : Finset ℂ) :=
  ∀ i∈S, ∀ j∈S, ∀ k∈S, ∀ l∈S, ∀ t, x k≠x l →
    Gauge.slope x y k l ∉ D → ratio x y i j k l t → z i-z j=t*(z k-z l)

theorem retains.fitted (h : retains S x y z D) (hd : d ∈ dirs S x y \ D) :
    ∃ b, ∀ i∈S, ∀ j∈S, along x y d i j → along x z b i j := by
  obtain ⟨hd,hD⟩ := mem_sdiff.mp hd
  obtain ⟨k,hk,l,hl,hx,rfl⟩ := mem_dirs.mp hd
  refine ⟨Gauge.slope x z k l,?_⟩
  intro i hi j hj he
  let t := (x i-x j)/(x k-x l)
  have ht : x i-x j=t*(x k-x l) :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr hx)).symm
  have hr : ratio x y i j k l t := by
    refine ⟨ht,?_⟩
    unfold along at he
    rw [he,ht,show y k-y l = Gauge.slope x y k l * (x k-x l) from along_slope hx]
    ring
  unfold along
  rw [h i hi j hj k hk l hl t hx hD hr,ht,
    show z k-z l = Gauge.slope x z k l * (x k-x l) from along_slope hx]
  ring

theorem retains.cost_zero (h : retains S x y z D) :
    ∃ g, cost S x y z D g = 0 := by
  choose! g hg using fun d hd => h.fitted (d:=d) hd
  refine ⟨g, sum_eq_zero fun d hd => sum_eq_zero fun t _ => ?_⟩
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have he := height_eq.mpr (hg d hd i (row_sub _ _ _ _ _ hi)
    j (row_sub _ _ _ _ _ hj) (row_along hi hj))
  rw [he,sub_self,map_zero]

theorem rigidity (h : Clean S x y) (hz : retains S x y z D)
    (hs : 2*(dirs S x y).card + 2*D.card < 3*S.card) :
    ∃ a b c, ∀ i∈S, z i = linear x y a b c i := by
  obtain ⟨u,v,hf⟩ := make_frame h.spanning
  obtain ⟨a,b,c,he⟩ := hf.affine_tail z
  obtain ⟨g,hg⟩ := hz.cost_zero
  have ht := hf.least h he D g
  rw [hg] at ht
  have hp : 0 < 2*(3*(S.card:ℝ)-2*((dirs S x y).card:ℝ)-2*(D.card:ℝ)) := by
    have hn : 2*((dirs S x y).card:ℝ)+2*(D.card:ℝ)<3*(S.card:ℝ) := by exact_mod_cast hs
    linarith
  have hu := le_of_mul_le_mul_left (ht.trans_eq (mul_zero _).symm) hp
  refine ⟨a,b,c,?_⟩
  intro i hi
  exact sub_eq_zero.mp (power_zero (x:=off x y z a b c) (le_antisymm hu (power_nonneg ..)) hi)

end Spectrum

end Directions
