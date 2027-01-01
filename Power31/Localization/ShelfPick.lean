/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfBetween

/-!
# Two genuine anchors fixed throughout a small interval
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool}


variable {H : ℕ} {p : ℂ → ℤ}

/-- An ordered pair comprising the first two elements of the list. -/
def Nearest (U : Finset ℂ) (p : ℂ → ℤ) (r : ℂ × ℂ) :=
  r.1 ∈ U ∧ r.2 ∈ U ∧ r.1 ≠ r.2 ∧ p r.1 ≤ p r.2 ∧
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → p r.2 ≤ p u ∨ p r.2 ≤ p v

theorem nearest_exists (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    ∃ r, Nearest U p r := by
  obtain ⟨x,hx,hm⟩ := exists_min_image _ p (show U.Nonempty from ⟨u,hu⟩)
  have he : (U.erase x).Nonempty := by
    by_cases h : u = x
    · exact ⟨v,mem_erase.mpr ⟨h ▸ hne.symm,hv⟩⟩
    exact ⟨u,mem_erase.mpr ⟨h,hu⟩⟩
  obtain ⟨y,hy,hm'⟩ := exists_min_image _ p he
  obtain ⟨hny,hy⟩ := mem_erase.mp hy
  refine ⟨(x,y),hx,hy,hny.symm,hm y hy,?_⟩
  intro z hz w hw hzw
  by_cases h : z = x
  · exact Or.inr (hm' w (mem_erase.mpr ⟨h ▸ hzw.symm,hw⟩))
  exact Or.inl (hm' z (mem_erase.mpr ⟨h,hz⟩))

def pair (U : Finset ℂ) (p : ℂ → ℤ) : ℂ × ℂ :=
  if h : ∃ r, Nearest U p r then h.choose else (0,0)

theorem pair_spec (p : ℂ → ℤ) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    Nearest U p (pair U p) := by
  have h := nearest_exists (p:=p) hu hv hne
  rw [pair,dite_eq_left h]
  exact h.choose_spec

def stable (P U : Finset ℂ) (i j : ℕ) :=
  ∀ u ∈ U, ∀ v ∈ U, ¬(i ≤ tick P u v ∧ tick P u v < j)

def Hits (P : Finset ℂ) (H t : ℕ) (y z : ℂ) :=
  z ≠ y ∧ Close H t (tick P z y)

theorem hits_iff : Hits P H t y z ↔
    z ≠ y ∧ t-H ≤ tick P z y ∧ tick P z y < t+H+1 := by
  unfold Hits Close
  exact and_congr_right fun _ => by omega

theorem hits_middle (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hu : u ∈ P) (hz : z ∈ P) (hs : Aside P i j up x z)
    (hi : i ≤ t-H) (hj : t+H+1 ≤ j)
    (hn : ¬(i ≤ tick P z u ∧ tick P z u < j))
    (h₁ : position P i up z ≤ position P i up u)
    (hxy : Hits P H t y x) (huy : Hits P H t y u) : Hits P H t y z := by
  have h := hs.sub hc hx hz hi (by omega) hj
  exact hits_iff.mpr (trapped hc hx hu hz hy (by omega) h.1
    (retain_order hc hz hu hi (by omega) h₁ hn) h.2
    (retain_order hc hz hu (by omega) hj h₁ hn) (hits_iff.mp hxy) (hits_iff.mp huy))

/-- Two usable companions can be replaced unconditionally by the first two on this side. -/
theorem hits_pair (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hs : ∀ z ∈ U, z ∈ P ∧ Aside P i j up x z)
    (hi : i ≤ t-H) (hj : t+H+1 ≤ j) (hf : stable P U i j)
    (hxy : Hits P H t y x) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
    (huy : Hits P H t y u) (hvy : Hits P H t y v) :
    let r := pair U (position P i up)
    r.1 ∈ U ∧ r.2 ∈ U ∧ r.1 ≠ r.2 ∧ Hits P H t y r.1 ∧ Hits P H t y r.2 := by
  let r := pair U (position P i up)
  have h : Nearest U (position P i up) r := pair_spec _ hu hv hne
  obtain ⟨hr₁,hr₂,hr₃,hr₄,hr₅⟩ := h
  have ht (z) (hz : z ∈ U) (hp : position P i up z ≤ position P i up r.2) :
      Hits P H t y z := by
    obtain ⟨hz',ha⟩ := hs z hz
    rcases hr₅ _ hu _ hv hne with h|h
    · exact hits_middle hc hx hy (hs _ hu).1 hz' ha hi hj (hf _ hz _ hu)
        (hp.trans h) hxy huy
    exact hits_middle hc hx hy (hs _ hv).1 hz' ha hi hj (hf _ hz _ hv)
      (hp.trans h) hxy hvy
  exact ⟨hr₁,hr₂,hr₃,ht _ hr₁ hr₄,ht _ hr₂ le_rfl⟩

end Directions.BandGap.Lift.Shelves
