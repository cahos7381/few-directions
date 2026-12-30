module

public import Addenda.Configurations.TightOutside

/-!
# The points outside a major row cannot all lie on its projection kernel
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

theorem Border.escape (h : Border S x y M) (ho : Ortho S u v)
    (hf : parallelFrame x y u v f)
    (hsingle : ∀ j∈S, (crowd S x j).card=1 → proj u v (f d) j = 0) (hd : d∈dirs S x y)
    (hm : M d=(dirs S x y).card) (hi : i∈S) (h₁ : holds (lane S x y d i) x) :
    False := by
  let A := S \ lane S x y d i
  have hA : A ⊆ S := sdiff_subset
  have hc : 3≤A.card := h.outside_card hd hm hi h₁
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1<A.card by omega)
  have hu (j) (hj : j∈A) : (crowd S x j).card=1 :=
    h.external hd hm hi h₁ (hA hj) (mem_sdiff.mp hj).2
  have he (j) (hj : j∈A) : proj u v (f d) j=0 := hsingle j (hA hj) (hu j hj)
  have hn : x p≠x q := fun he' => hpq ((crowd_one (hA hp)).mp (hu p hp) q (hA hq) he')
  let a := Gauge.slope x y p q
  have ha : a∈dirs S x y := here (hA hp) (hA hq) hn
  have hr : normal f d a := normal_of_proj hf (along_slope hn) hn
    ((he p hp).trans (he q hq).symm)
  have hs : A ⊆ lane S x y a p := by
    intro j hj
    exact row_mem.mpr ⟨hA hj,height_eq.mpr (hr.along_of_eq h.chart hf (hA hj) (hA hp)
      ((he j hj).trans (he p hp).symm))⟩
  have hq' : 2 < M a := by
    have ht := (card_le_card hs).trans (h.cap a ha _ ⟨p,hs hp,q,hs hq,hn⟩)
    omega
  obtain ⟨j,hj,hj'⟩ := proj_nonzero ho (f d)
  have hj₀ : j∈lane S x y d i :=
    by_contra fun hj₁ => hj' (he j (mem_sdiff.mpr ⟨hj,hj₁⟩))
  have hw : 2 ≤ (crowd S x j).card := by
    by_contra! hw
    have := crowd_pos hj x
    exact hj' (hsingle j hj (by omega))
  obtain ⟨k,hk,hne,hk'⟩ := partner hj (h.active hj hw ha hq')
  have hka := (Gauge.slope_eq hne).mp hk'
  have ht : k∈lane S x y d i := by
    by_contra h₀
    exact hj' ((hr.proj_eq hf hka).trans (he k (mem_sdiff.mpr ⟨hk,h₀⟩)))
  have hkd := (Gauge.slope_eq hne).mpr (row_along hj₀ ht)
  exact hr.ne (hkd.symm.trans hk')

theorem Border.second (h : Border S x y M) (hd : d∈dirs S x y)
    (hm : M d=(dirs S x y).card) :
    ∃ a∈dirs S x y, M a=(dirs S x y).card ∧ a≠d := by
  obtain ⟨u,v,f,ho,hf⟩ := normalize h.chart
  obtain ⟨i,hi,h₁⟩ := every_dir hd
  by_contra! he
  refine h.escape ho hf ?_ hd hm hi h₁
  intro j hj hw
  by_cases hp : u j = 0 ∧ v j = 0
  · simp [proj,hp.1,hp.2]
  obtain ⟨a,ha,hm',hz⟩ := h.major hj hw ho hf hp
  rwa [he a ha hm'] at hz

end Tight

end Directions
