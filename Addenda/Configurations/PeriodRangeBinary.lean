module

public import Addenda.Results.JamisonFlatPeriod

/-!
# Short additive certificates for every prescribed denominator
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

def step (S : Finset ℕ) (j : ℕ) :=
  ∃ u∈S,∃ v∈S,∃ z∈S,u<j ∧ v<j ∧ z≤1 ∧ u+v=j+z

def seed (S : Finset ℕ) (d : ℕ) :=
  S⊆range d ∧ 0∈S ∧ (1<d → 1∈S) ∧ ∀ j∈insert d S,1<j → step S j

theorem step.more (hs : step S n) (h : S⊆T) : step T n := by
  obtain ⟨u,hu,v,hv,z,hz,hh⟩ := hs
  exact ⟨u,h hu,v,h hv,z,h hz,hh⟩

theorem seed_one : seed {0} 1 := by
  refine ⟨by simp,by simp,by simp,?_⟩
  intro j hj h
  simp only [mem_insert,mem_singleton] at hj
  omega

theorem seed_two : seed {0,1} 2 := by
  refine ⟨by decide,by simp,by simp,?_⟩
  intro j hj h
  simp only [mem_insert,mem_singleton] at hj
  have hj' : j=2 := by omega
  subst j
  exact ⟨1,by simp,1,by simp,0,by simp,by decide⟩

theorem seed.lift (hs : seed S h) (hh : 1<h) (hd : h<d) (he : d≤2*h) (hl : 2*h≤d+1) :
    seed (insert h S) d := by
  have hu : S⊆insert h S := subset_insert ..
  refine ⟨insert_subset (mem_range.mpr hd) (hs.1.trans (range_mono hd.le)),
    hu hs.2.1,fun _ => hu (hs.2.2.1 hh),?_⟩
  intro j hj hj'
  rcases mem_insert.mp hj with hj|hj
  · subst j
    have hv : 2*h-d∈insert h S := by
      rcases show 2*h-d=0 ∨ 2*h-d=1 by omega with hv|hv
      · rw [hv];exact hu hs.2.1
      rw [hv];exact hu (hs.2.2.1 hh)
    exact ⟨_,mem_insert_self ..,_,mem_insert_self ..,_,hv,by omega⟩
  exact (hs.2.2.2 j hj hj').more hu

end PeriodRange

end Directions
