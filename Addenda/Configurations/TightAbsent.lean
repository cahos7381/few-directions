module

public import Addenda.Configurations.TightUnit

/-!
# Each noncentral singleton misses a direction of half the total weight plus one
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

theorem Border.lower (h : Border S x y M) : 5≤(dirs S x y).card := by
  have := h.size
  have := h.large
  omega

theorem Border.gap (h : Border S x y M) (hi : i∈S)
    (hw : (crowd S x i).card=1) : ∃ d∈dirs S x y, ¬holds (lane S x y d i) x := by
  by_contra! h₀
  have he (d) (hd : d∈dirs S x y) : M d = 1+(views S x y i d).card := by
    rw [←h.full hd hi (h₀ d hd),lane_card h.chart hi,hw]
  have ht := sum_congr rfl he
  rw [h.eq,sum_add_distrib,sum_const,smul_eq_mul] at ht
  have := h.size
  have := view_count hi x y
  have := h.large
  omega

theorem Border.major (h : Border S x y M) (hi : i∈S)
    (hw : (crowd S x i).card=1) (ho : Ortho S u v)
    (hf : parallelFrame x y u v f) (hp : ¬(u i=0 ∧ v i=0)) :
    ∃ d∈dirs S x y, M d=(dirs S x y).card ∧ proj u v (f d) i=0 := by
  obtain ⟨d,hd,h₀⟩ := h.gap hi hw
  have he := h.idle ho hf hd hi h₀
  have hv : (views S x y i d).card=0 := by
    have := mt (views_pos hi).mp h₀
    omega
  have ht (a) (ha : a∈dirs S x y) :
      M a + 1 = 1+(views S x y i a).card+1 + (if a=d then M d-1 else 0) := by
    by_cases hn : a=d
    · subst a
      rw [ite_eq_left rfl,hv]
      have := h.cap.two hd
      omega
    have hh : holds (lane S x y a i) x := by
      by_contra h₁
      exact hp (joint_zero hf hn (h.idle ho hf ha hi h₁) he)
    rw [ite_eq_right hn,← h.full ha hi hh,lane_card h.chart hi,hw,add_zero]
  have hs := sum_congr rfl ht
  rw [sum_add_distrib,h.eq,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_ite_eq',ite_eq_left hd,sum_const,smul_eq_mul] at hs
  have := h.size
  have := view_count hi x y
  have := h.cap.two hd
  exact ⟨d,hd,by omega,he⟩

theorem Border.exists_major (h : Border S x y M) :
    ∃ d∈dirs S x y, M d=(dirs S x y).card := by
  obtain ⟨u,v,f,ho,hf⟩ := normalize h.chart
  obtain ⟨i,hi,j,hj,hn,hw,hv⟩ := h.singles
  have he : u i≠u j := mt (hf.1 i j).mp hn
  by_cases hp : u i=0
  · obtain ⟨d,hd,hm,_⟩ := h.major hj hv ho hf (fun hh => he (hp.trans hh.1.symm))
    exact ⟨d,hd,hm⟩
  obtain ⟨d,hd,hm,_⟩ := h.major hi hw ho hf (fun hh => hp hh.1)
  exact ⟨d,hd,hm⟩

end Tight

end Directions
