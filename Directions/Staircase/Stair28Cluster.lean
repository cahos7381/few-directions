module

public import Directions.Staircase.Stair28Hits

/-!
# The full cluster interval at every field-degree jump
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)
variable {α x r a b δ : ℝ} {f : ℕ → ℕ} {F : Class}

variable {Q u : ℕ}

def atJump (k Q u : ℕ) (f : ℕ → ℕ) (j : ℕ) := scaled f ((k+1)*(u+Q*j))

theorem closed_interval {g : ℕ → ℝ}
    (hl : ∀ r<a, ∀ᶠ n in atTop, r < g n)
    (hu : ∀ r>b, ∀ᶠ n in atTop, g n < r)
    (hx : MapClusterPt x atTop g) : x ∈ Set.Icc a b := by
  rw [mapClusterPt_iff_frequently] at hx
  constructor
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    obtain ⟨_,h₁,h₂⟩ := ((hx (Set.Iio r) (Iio_mem_nhds hr)).and_eventually (hl r hr')).exists
    exact h₂.not_ge (le_of_lt h₁)
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨_,h₁,h₂⟩ := ((hx (Set.Ioi r) (Ioi_mem_nhds hr')).and_eventually (hu r hr)).exists
  exact h₂.not_ge (le_of_lt h₁)

theorem Law.intersect (hf : Law f (edge (k+1))) (hk : 0<k) (hQ : 0<Q)
    (ha : a<level k) (hab : a<b) (hs : min (level k) (base (k+1) Q u)<b) :
    ∃ᶠ j : ℕ in atTop, atJump k Q u f j ∈ Set.Ioo a b := by
  have h₁ := along (by omega : 0<k+1) hQ u
  have h₂ : Tendsto (fun j => u+Q*j) atTop atTop := by
    simpa using along (by decide : 0<1) hQ u
  have hl := h₂.eventually (hf.single hk ha)
  by_cases h : level k<b
  · let c := max (level k) (base (k+1) Q u)
    have hu := h₁.eventually (hf.upper hk (edge_mono hk) h)
    have hh := hit (show 0<k+1 by omega) hQ (u:=u)
      (by unfold c;linarith [le_max_right (level k) (base (k+1) Q u)] :
        base (k+1) Q u < c+1)
      (by unfold c;linarith [le_max_left (level k) (base (k+1) Q u)] : a<c+1)
    refine (hh.and_eventually (hl.and hu)).mono ?_
    rintro j ⟨⟨he,-⟩,hw,ht⟩
    exact ⟨hw.elim id (fun eq => he.trans_le eq.ge),ht⟩
  have ht := (min_lt_iff.mp hs).resolve_left h
  have hu := h₂.eventually (hf.jumpUpper (by omega))
  refine ((hit (by omega : 0<k+1) hQ ht hab).and_eventually (hl.and hu)).mono ?_
  rintro j ⟨⟨he,he'⟩,hw,hv⟩
  exact ⟨hw.elim id (fun eq => he.trans_le eq.ge),hv.trans_lt he'⟩

theorem Law.progression (hf : Law f (edge (k+1))) (hk : 0<k) (hQ : 0<Q) (u : ℕ) :
    MapClusterPt x atTop (atJump k Q u f) ↔
      x ∈ Set.Icc (min (level k) (base (k+1) Q u)) (level k) := by
  constructor
  · apply closed_interval
    · intro r hr
      have ht := lt_min_iff.mp hr
      have hh : Tendsto (fun j => u+Q*j) atTop atTop := by
        simpa using along (by decide : 0<1) hQ u
      filter_upwards [hh.eventually (hf.single hk ht.1),lower_base (by omega) hQ ht.2] with j hs he
      exact hs.elim id (fun eq => he.trans_le eq.ge)
    intro r hr
    exact (along (by omega : 0<k+1) hQ u).eventually (hf.upper hk (edge_mono hk) hr)
  rintro ⟨hl,hu⟩
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  exact (hf.intersect hk hQ (u:=u) (ha.trans_le hu) (ha.trans hb) (hl.trans_lt hb)).mono
    fun _ h => hs h

theorem base_all (k : ℕ) : base k 1 0 = level k := by
  have h : excluded 1 0=1 := by simp [excluded]
  rw [base,h,phiRatio,Nat.totient_one,level_eq]
  simp

theorem Law.cluster (hf : Law f (edge (k+1))) (hk : 0<k) :
    MapClusterPt x atTop (scaled f) ↔ x ∈ Set.Icc (level (k+1)) (level k) := by
  constructor
  · apply closed_interval
    · intro r hr
      have ht := hf.lower (show 0<k+1 by omega) (edge_one (by omega))
        (edge_mono (by omega : 0<k+1)).le hr
      exact ht.mono fun n h => h.resolve_right
        (fun ⟨_,he,_⟩ => (edge_mono (by omega : 0<k+1)).ne he)
    exact fun r hr => hf.upper hk (edge_mono hk) hr
  intro hx
  have hu := (hf.progression (x:=x) hk (by decide : 0<1) 0).mpr
    (by rw [base_all,min_eq_right (level_anti hk).le];exact hx)
  rw [mapClusterPt_iff_frequently] at hu ⊢
  intro s hs
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j,hn,he⟩ := frequently_atTop.mp (hu s hs) N
  exact ⟨(k+1)*(0+1*j),by simpa using hn.trans (Nat.le_mul_of_pos_left j (by omega : 0<k+1)),he⟩

end Arithmetic.Stair
end Directions
