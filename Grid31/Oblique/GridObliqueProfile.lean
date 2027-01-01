/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Oblique.GridObliqueBlock
public import Grid31.Grid.GridBridge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Congruence modulo three and paired parameter windows. -/

namespace Oblique

variable {ι : Type*} {S : Finset ι} {N : ℕ} {Z X Y : ι → ℤ}

def back (p : Profile S Z X N) (j : ι) := 1-p.param j

theorem back_size (p : Profile S Z X N) (hz : Set.InjOn Z ↑S) :
    (S.image (back p)).card = S.card := by
  have hin : Set.InjOn (back p) ↑S := by
    intro i hi j hj h
    exact p.inj hz hi hj (by unfold back at h;omega)
  exact card_image_of_injOn hin

theorem back_sub (p : Profile S Z X N) :
    S.image (back p) ⊆ parameters N p.offset :=
  image_subset_iff.mpr fun _ hi => mirror (p.mem hi)

theorem congruence (p : Profile S Z X N) {j : ι} (hj : j ∈ S) :
    (3:ℤ) ∣ Z j+p.shift ∨ (3:ℤ) ∣ (Z j+p.shift)-1 :=
  Int.prime_three.dvd_mul.mp ((show (3:ℤ) ∣ 6 by decide).trans
    ⟨_,(p.eqn j hj).symm⟩)

theorem common_class (p : Profile S Z X N) (q : Profile S Z Y N)
    (h₀ : ∃ i ∈ S, Z i = 0) (h₁ : ∃ i ∈ S, ¬(3:ℤ) ∣ Z i) :
    (3:ℤ) ∣ q.shift-p.shift := by
  obtain ⟨i,hi,hi'⟩ := h₀
  obtain ⟨j,hj,hj'⟩ := h₁
  have h := congruence p hi
  have h' := congruence p hj
  have g := congruence q hi
  have g' := congruence q hj
  omega

/-- A common center would force each pair of opposite parameters to represent
the very same point. There are too many points to take only one from each pair. -/
theorem distinct_shift (p : Profile S Z X N) (q : Profile S Z Y N)
    (hz : Set.InjOn Z ↑S) (hm : ∀ i j, X i = X j → Y i = Y j → i = j)
    (hn : 10000 ≤ N) (hs : 2*count N ≤ S.card+2) : p.shift ≠ q.shift := by
  intro he
  have hd : Disjoint (S.image p.param) (S.image (back p)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,hji⟩ := mem_image.mp hz'
    unfold back Profile.param at hji
    have hp : height (Z j+p.shift) = height (Z i+p.shift) := by
      rw [← hji]
      unfold height
      ring
    have hq : height (Z j+q.shift) = height (Z i+q.shift) := by rwa [← he]
    rw [← p.eqn j hj,← p.eqn i hi] at hp
    rw [← q.eqn j hj,← q.eqn i hi] at hq
    have h := hm j i (flip_inj N p.rev (by omega)) (flip_inj N q.rev (by omega))
    subst j
    omega
  have hle := card_le_card (Finset.union_subset p.subset (back_sub p))
  rw [card_union_of_disjoint hd,card_image_of_injOn (p.inj hz),back_size p hz,
    parameters_card] at hle
  have := height_block_le N p.offset
  have := count_near hn
  omega

theorem ordered (p : Profile S Z X N) (q : Profile S Z Y N)
    (hz : Set.InjOn Z ↑S) (hn : 10000 ≤ N) (hs : 2*count N ≤ S.card+2)
    (hd : 3 ≤ q.shift-p.shift) :
    q.shift-p.shift = 3 ∧ S.card+2 = 2*count N ∧
    Placement N 0 p.offset ∧ Placement N 0 q.offset := by
  have h₀ := card_image_of_injOn (p.inj hz)
  have h₁ := back_size q hz
  have u : Near N p.offset (S.image p.param) := ⟨hn,p.subset,h₀.symm ▸ hs⟩
  have v : Near N q.offset (S.image (back q)) := ⟨hn,back_sub q,h₁.symm ▸ hs⟩
  have uv : Link (S.image p.param) (S.image (back q)) (q.shift-p.shift) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨i,hi,by unfold back Profile.param;omega⟩
  have vu : Link (S.image (back q)) (S.image p.param) (q.shift-p.shift) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨i,hi,by unfold back Profile.param;omega⟩
  have he := u.match_windows v hd uv vu
  rwa [h₀] at he

theorem aligned (p : Profile S Z X N) (q : Profile S Z Y N)
    (hz : Set.InjOn Z ↑S) (hm : ∀ i j, X i = X j → Y i = Y j → i = j)
    (hn : 10000 ≤ N) (hs : 2*count N ≤ S.card+2)
    (h₀ : ∃ i ∈ S, Z i = 0) (h₁ : ∃ i ∈ S, ¬(3:ℤ) ∣ Z i) :
    (q.shift-p.shift = 3 ∨ p.shift-q.shift = 3) ∧ S.card+2 = 2*count N ∧
    Placement N 0 p.offset ∧ Placement N 0 q.offset := by
  have he := distinct_shift p q hz hm hn hs
  have hx := common_class p q h₀ h₁
  rcases (show 3 ≤ q.shift-p.shift ∨ 3 ≤ p.shift-q.shift by omega) with hh|hh
  · obtain ⟨h,r⟩ := ordered p q hz hn hs hh
    exact ⟨.inl h,r⟩
  obtain ⟨h,g,w,t⟩ := ordered q p hz hn hs hh
  exact ⟨.inr h,g,t,w⟩

end Oblique

end Directions.Grid
