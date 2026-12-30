/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedRepair
public import Lift30.Thresholds.FixedHex
/-!
# Maximal extensions preserving all directions and every coordinate field
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

/-- A complete list of points that can be adjoined without introducing a
direction or a collinearity. All these points can be adjoined together. -/
structure Hull (P Q : Finset ℂ) : Prop where
  sub : P⊆Q
  general : General Q
  same : lines P=lines Q
  maximal : ∀ R : Finset ℂ, P⊆R → General R → (lines R).card≤(lines P).card → R⊆Q

theorem Hull.unique (h : Hull P Q) (h' : Hull P R) : Q=R :=
  Subset.antisymm (h'.maximal Q h.sub h.general (by rw [h.same]))
    (h.maximal R h'.sub h'.general (by rw [h'.same]))

theorem Hull.over (h : Hull P Q) (hp : Over K P) : Over K Q :=
  same_field hp h.sub (by rw [h.same])

theorem Hull.iff (h : Hull P Q) (hs : P⊆R) :
    General R ∧ (lines R).card≤(lines P).card ↔ R⊆Q := by
  refine ⟨fun he => h.maximal R hs he.1 he.2,?_⟩
  intro hr
  refine ⟨h.general.mono hr,?_⟩
  rw [h.same,card_lines,card_lines]
  exact card_le_card (codes_mono hr)

theorem Hull.intermediate (h : Hull P Q) (hs : P⊆R) (ht : R⊆Q) : Hull R Q := by
  have hm := ((h.iff hs).mpr ht).2
  have he := same_lines hs hm
  exact ⟨ht,h.general,he.symm.trans h.same,
    fun S hs' hg h' => h.maximal S (hs.trans hs') hg (h'.trans hm)⟩

theorem Hull.mem (h : Hull P Q) :
    z∈Q ↔ General (insert z P) ∧ (lines (insert z P)).card≤(lines P).card := by
  rw [h.iff (subset_insert ..),insert_subset_iff,and_iff_left h.sub]

theorem Hull.affine (h : Hull P Q) (F : PlaneMap) : Hull (P.image F) (Q.image F) := by
  refine ⟨image_mono _ h.sub,h.general.image_affine F,same_lines (image_mono _ h.sub)
    (by rw [card_lines_affine,card_lines_affine,h.same]),?_⟩
  intro S hS hg hm
  have hs := image_mono F.symm hS
  rw [image_affine_symm] at hs
  have ht := h.maximal _ hs (hg.image_affine F.symm)
    (by rw [card_lines_affine];rwa [card_lines_affine] at hm)
  have he := image_mono F ht
  simpa only [image_image,Function.comp_def,AffineEquiv.apply_symm_apply,
    Finset.image_id'] using he

theorem Hull.preserved (h : Hull P Q) : codes Q=codes P := by
  apply Eq.symm
  exact eq_of_subset_of_card_le (codes_mono h.sub) (by rw [←card_lines,←card_lines,h.same])

/-- The old points supply two nonparallel lines for each new point. -/
theorem coordinates_of_directions (hg : General Q) (hs : P⊆Q)
    (he : codes Q=codes P) (hn : 2≤P.card) (hp : ∀ x∈P, PointOver K x) :
    ∀ z∈Q, PointOver K z := by
  intro z hz
  by_cases hz' : z∈P
  · exact hp _ hz'
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hn
  have hza : z≠a := by rintro rfl;exact hz' ha
  have hzb : z≠b := by rintro rfl;exact hz' hb
  have find {x : ℂ} (hx : x∈P) (hne : z≠x) :
      ∃ y : ℂ, PointOver K y ∧ y≠0 ∧ code y=code (x-z) ∧ ∃ r : ℝ, r • y = x-z := by
    have hv := code_sub_mem (hs hx) hz hne.symm
    rw [he] at hv
    obtain ⟨u,hu,v,hv,huv,hh⟩ := mem_codes.mp hv
    exact ⟨_,point_sub (hp _ hu) (hp _ hv),sub_ne_zero.mpr huv,hh,
      (code_eq_iff (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr huv)).mp hh.symm⟩
  obtain ⟨x,hx,hx',hx'',r,hr⟩ := find ha hza
  obtain ⟨y,hy,hy',hy'',s,hs'⟩ := find hb hzb
  have hdet : det y x≠0 := by
    intro hd
    apply hg _ hz _ (hs ha) _ (hs hb) hza hzb hab
    rw [collinear_iff_code hza hzb,←hx'',←hy'']
    exact ((code_eq_iff_det hy' hx').mpr hd).symm
  have hv : PointOver K (r • x + (-s) • y) := by
    rw [hr,neg_smul,hs',show a-z + -(b-z)=a-b by ring]
    exact point_sub (hp _ ha) (hp _ hb)
  have hu := point_smul (solve_point hx hy hdet hv).1 hx
  rw [hr] at hu
  simpa using point_sub (hp _ ha) hu

theorem Hull.coordinates (h : Hull P Q) (hn : 2≤P.card)
    (hp : ∀ x∈P, PointOver K x) : ∀ z∈Q, PointOver K z :=
  coordinates_of_directions h.general h.sub h.preserved hn hp

end Directions.BandGap.Lift.Drop
