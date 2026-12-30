module

public import Addenda.Configurations.TightContact

/-!
# All duplicated sites in the equality case have multiplicity two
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

structure Border (S : Finset ι) (x y : ι → ℂ) (M : ℂ → ℕ) : Prop
    extends Exact S x y M where
  size : S.card+2=2*(dirs S x y).card
  large : 8≤S.card

theorem Border.fan (h : Border S x y M) (hi : i∈S)
    (hw : 2 ≤ (crowd S x i).card) (hd : d∈dirs S x y) :
    (views S x y i d).card + 2 ≤ M d := by
  by_cases hh : holds (lane S x y d i) x
  · have he := h.full hd hi hh
    rw [lane_card h.chart hi] at he
    omega
  have hl := mt (views_pos hi).mp hh
  have hm := h.cap.two hd
  omega

theorem Border.double (h : Border S x y M) (hi : i∈S) :
    (crowd S x i).card ≤ 2 := by
  by_contra! hw
  obtain ⟨a,ha,hha⟩ := meets_some h.chart hi
  obtain ⟨b,hb,hhb,hne⟩ : ∃ b∈dirs S x y, holds (lane S x y b i) x ∧ b≠a := by
    by_contra! hg
    have hall (j) (hj : j∈S) : height x y a j = height x y a i := by
      by_cases he : x j=x i
      · exact (row_mem.mp (lane_of_equal h.chart hi hj he.symm a)).2
      have ht := hg _ (here hj hi he) ((views_pos hi).mp
        (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,he⟩,rfl⟩⟩))
      rw [←ht]
      exact height_eq.mpr (along_slope he)
    apply h.chart.spans.affine a (height x y a i)
    intro j hj
    rw [←hall j hj]
    unfold height
    ring
  let t := (crowd S x i).card-2
  have he (d) (hd : d∈dirs S x y) :
      (views S x y i d).card+2+ (if d=a then t else 0) + (if d=b then t else 0) ≤ M d := by
    by_cases hd' : d=a
    · subst d
      have ht := h.full ha hi hha
      rw [lane_card h.chart hi] at ht
      simp only [↓reduceIte,hne.symm]
      unfold t
      omega
    by_cases hd'' : d=b
    · subst d
      have ht := h.full hb hi hhb
      rw [lane_card h.chart hi] at ht
      simp only [↓reduceIte,hne]
      unfold t
      omega
    simpa [hd',hd''] using h.fan hi hw.le hd
  have ht := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    sum_ite_eq',sum_ite_eq',ite_eq_left ha,ite_eq_left hb,h.eq] at ht
  have hs := h.size
  have hu := view_count hi x y
  unfold t at ht
  omega

theorem Border.cost (h : Border S x y M) (hi : i∈S)
    (hw : 2 ≤ (crowd S x i).card) (hd : d∈dirs S x y) :
    (views S x y i d).card+2=M d := by
  apply (sum_eq_sum_iff_of_le (fun e he => h.fan hi hw (d:=e) he)).mp _ d hd
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.eq]
  have := h.double hi
  have := view_count hi x y
  have := h.size
  omega

theorem Border.active (h : Border S x y M) (hi : i∈S)
    (hw : 2 ≤ (crowd S x i).card) (hd : d∈dirs S x y) (hm : 2<M d) :
    holds (lane S x y d i) x := by
  have := h.cost hi hw hd
  exact (views_pos hi).mp (by omega)

end Tight

end Directions
