/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalTranslated

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Coordinates and rank bounds for an angular gap. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

def gap (D : Finset ℝ) (x y : ℝ) := D.filter fun z => x < z ∧ z < y

def band (D : Finset ℝ) (x y : ℝ) := D.filter fun z => x ≤ z ∧ z ≤ y

def part (D : Finset ℝ) (x y : ℝ) := D.filter fun z => x ≤ z ∧ z < y

def segment (D : Finset ℝ) (x y : ℝ) :=
  (gap D x y).image (fun z => (z-x)/(y-z))

def leftWing (D : Finset ℝ) := (D.filter (· < 0)).image (fun z => -z)

def rightWing (D : Finset ℝ) (x : ℝ) := (D.filter (x < ·)).image (fun z => z-x)

def mix (x u y v : ℝ) := (x*u+y*v)/(u+v)

theorem mix_swap (x u y v : ℝ) : mix x u y v = mix y v x u := by
  unfold mix
  rw [add_comm (x*u),add_comm u]

theorem mix_lt (hxy : x < y) (hu : 0 < u) (hv : 0 < v) :
    x < mix x u y v ∧ mix x u y v < y := by
  unfold mix
  rw [div_lt_iff₀ (add_pos hu hv),lt_div_iff₀ (add_pos hu hv)]
  constructor <;> nlinarith

theorem slope_mix (_hx : x < z) (hy : z < y) (hu : 0 < u) (hv : 0 < v) :
    (z-x)/(y-z) = v/u ↔ z = mix x u y v := by
  unfold mix
  rw [div_eq_div_iff (sub_pos.mpr hy).ne' hu.ne',eq_div_iff (add_pos hu hv).ne']
  constructor <;> intro h <;> linarith

theorem mix_ratio (hxy : x < y) (hz : mix x u y v ∈ D) (hu : 0 < u) (hv : 0 < v) :
    v/u ∈ segment D x y := by
  have h := mix_lt hxy hu hv
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hz,h⟩,(slope_mix h.1 h.2 hu hv).mpr rfl⟩

theorem segment_repr (h : Saturated E F (segment D x y))
    (hz : z ∈ D) (hx : x < z) (hy : z < y) :
    ∃ u ∈ F, ∃ v ∈ E, z = mix x u y v := by
  have h₁ : (z-x)/(y-z) ∈ segment D x y :=
    mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hx,hy⟩,rfl⟩
  obtain ⟨v,hv,u,hu,he⟩ := h.repr h₁
  exact ⟨u,hu,v,hv,(slope_mix hx hy (h.positive _ hu) (h.pos _ hv)).mp he⟩

theorem part_card (hxy : x ≤ y) (D : Finset ℝ) :
    idx D x + (part D x y).card = idx D y := by
  have h : (D.filter (· < y)).filter (· < x) = D.filter (· < x) := by
    rw [filter_filter]
    apply filter_congr
    intro z _
    exact and_iff_right_of_imp (fun h => h.trans_le hxy)
  have g : (D.filter (· < y)).filter (fun z => ¬z < x) = part D x y := by
    ext z
    simp [part,and_assoc,and_comm]
  have := card_filter_add_card_filter_not (s:=D.filter (· < y)) (· < x)
  rw [h,g] at this
  exact this

theorem gap_card (hx : x ∈ D) (hxy : x < y) :
    idx D x + 1 + (gap D x y).card = idx D y := by
  have h : part D x y = insert x (gap D x y) := by
    ext z
    simp only [part,gap,mem_insert,mem_filter]
    constructor
    · rintro ⟨hz,h,h'⟩
      exact h.eq_or_lt.imp Eq.symm (fun he => ⟨hz,he,h'⟩)
    rintro (rfl|⟨hz,h,h'⟩)
    · exact ⟨hx,le_rfl,hxy⟩
    exact ⟨hz,h.le,h'⟩
  have := part_card hxy.le D
  rw [h,card_insert_of_notMem (by simp [gap])] at this
  omega

theorem band_card (hy : y ∈ D) (hxy : x ≤ y) :
    idx D x + (band D x y).card = idx D y + 1 := by
  have h : band D x y = insert y (part D x y) := by
    ext z
    simp only [part,band,mem_insert,mem_filter]
    constructor
    · rintro ⟨hz,h,h'⟩
      exact h'.eq_or_lt.imp id (fun he => ⟨hz,h,he⟩)
    rintro (rfl|⟨hz,h,h'⟩)
    · exact ⟨hy,hxy,le_rfl⟩
    exact ⟨hz,h,h'.le⟩
  rw [h,card_insert_of_notMem (by simp [part]),←add_assoc,part_card hxy]

end Directions.Critical
