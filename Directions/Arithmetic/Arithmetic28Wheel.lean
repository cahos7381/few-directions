module

public import Directions.Arithmetic.Arithmetic28Sharp
public import Directions.Occupancy.Spectrum

/-!
# The trace of the whole ambient order for a centred configuration

When the support has density exactly 3/4 its missing positions can
prevent every four-term run. The positions 0, 1, 2, 4 work instead.
Conversely an admissible ambient order realizes every feasible centred
pattern over the field.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Arithmetic

open Corona Phase
variable {K : IntermediateField ℚ ℝ} {P D : Finset ℂ} {h q n m : ℕ} {p w z : ℂ}

/-- The alternative fourth test avoids an entire missing residue class mod four. -/
theorem ratio_skip (hz : z≠0) (hw : w≠0) (hn : w≠1) (hs : w^2≠1) :
    ratio z (w*z) (w^2*z) (w^4*z) = 1 + (w + w⁻¹) := by
  rw [ratio, show w*z-z = (w-1)*z by ring,show w^4*z-w^2*z = w^2*(w^2-1)*z by ring]
  have h := sub_ne_zero.mpr hn
  have h' := sub_ne_zero.mpr hs
  field_simp
  ring

theorem Over.trace_skip (h : Over K P) (F : PlaneMap) (hw : w≠0) (hn : w≠1) (hs : w^2≠1)
    (ha : z∈codes (P.image F)) (hb : w*z∈codes (P.image F))
    (hc : w^2*z∈codes (P.image F)) (hd : w^4*z∈codes (P.image F)) :
    ∃ t ∈ K, (t:ℂ) = w + w⁻¹ := by
  obtain ⟨t,ht,he⟩ := h.cross F ha hb hc hd
  rw [ratio_skip (unit_ne (Corona.codes_unit ha)) hw hn hs] at he
  refine ⟨t-1,K.sub_mem ht K.one_mem,?_⟩
  push_cast
  rw [he]
  ring

theorem three_in_support (hh : 0<h) (hw : IsPrimitiveRoot w h)
    (hs : D ⊆ roots h) (hd : 2*h < 3*D.card) :
    ∃ z∈D, w*z∈D ∧ w^2*z∈D := by
  let U := roots h
  have hU : U.card=h := card_roots hh
  let E := fun i : ℕ => U.filter (fun z => w^i*z ∉ D)
  have he (i : ℕ) : (E i).card ≤ U.card-D.card := by
    have hx : (E i).image (w^i*·) ⊆ U \ D := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hr,hx⟩ := mem_filter.mp hx
      have ht : w^i∈roots h :=
        (mem_roots hh).mpr (by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
      exact mem_sdiff.mpr ⟨mul_mem_roots hh ht hr,hx⟩
    have hb := card_le_card hx
    rwa [card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero i (hw.ne_zero hh.ne'))),
      card_sdiff_of_subset hs] at hb
  by_contra! hn
  have hx : U ⊆ (range 3).biUnion E := by
    intro z hz
    apply mem_biUnion.mpr
    by_cases h0 : z∈D
    · by_cases h1 : w*z∈D
      · exact ⟨2,by decide,mem_filter.mpr ⟨hz,hn z h0 h1⟩⟩
      exact ⟨1,by decide,mem_filter.mpr ⟨hz,by simpa using h1⟩⟩
    exact ⟨0,by decide,mem_filter.mpr ⟨hz,by simpa using h0⟩⟩
  have hle := (card_le_card hx).trans (card_biUnion_le.trans
    (sum_le_sum (fun i _ => he i)))
  rw [sum_const,card_range,smul_eq_mul] at hle
  have := card_le_card (show D⊆U from hs)
  omega

theorem Over.pattern_order (hp : Over K P) (hs : InPattern P p q h) :
    Admissible K (2*(q*h)) := by
  obtain ⟨_,hq,_,hn⟩ := hs.parameters
  obtain ⟨hh,hx,F,_,he,_⟩ := pattern_codes hs
  have hl := hs.valid.2.2
  have ha : codes (P.image F) ⊆ roots (2*(q*h)) := by
    rw [he]
    exact wheel_roots hq (by omega)
  have hc : (codes (P.image F)).card + h = 2*(q*h) := by
    rw [card_codes_affine,←card_lines,hl,dir_add hq]
  have hh' := Nat.mul_le_mul_right h hq
  by_cases hf : q=2
  · subst q
    let w := exp (2*Real.pi*I/(2*(2*h):ℕ))
    have hw : IsPrimitiveRoot w (2*(2*h)) := isPrimitiveRoot_exp _ (by omega)
    obtain ⟨z,hz,hz',hz''⟩ := three_in_support (by omega) hw ha (by omega)
    have h4 : w^4∈roots h := by
      rw [mem_roots (by omega),←pow_mul,show 4*h=2*(2*h) by omega,hw.pow_eq_one]
    have hper : Periodic (codes (P.image F)) h := by rw [he];exact hx.periodic
    exact ⟨by omega,w,hw,hp.trace_skip F (hw.ne_zero (by omega)) (hw.ne_one (by omega))
      (hw.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) (by omega))
      hz hz' hz'' (hper _ h4 z hz)⟩
  have hq3 := Nat.mul_le_mul_right h (show 3≤q by omega)
  apply hp.admissible F (by omega) _ ha
  · rw [card_roots (by omega)]
    rw [card_codes_affine,←card_lines] at hc
    omega
  exact fun _ hx _ hy => mul_mem_roots (by omega) hx hy

theorem Admissible.chart (ha : Admissible K h) :
    ∃ F : PlaneMap, ∀ x∈insert (0:ℂ) (roots h), PointOver K (F x) := by
  obtain ⟨u,hn,_,hx⟩ := ha.axes
  let F := changeAxes 1 0 0 u⁻¹ 0 0 (by simp [hn])
  refine ⟨F,?_⟩
  intro x h
  have hh : Axes K u x := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨by simp,0,by simp,by simp⟩
    exact hx x h
  obtain ⟨hr,a,ha,he⟩ := hh
  refine ⟨by simpa [F] using hr,?_⟩
  have hi : (F x).im = a := by
    simp only [F,changeAxes_im,zero_mul,zero_add,add_zero,he]
    field_simp
  rwa [hi]

theorem centred_attain (ha : Admissible K (2*(q*h))) (hs : Feasible n m q h)
    (hm : m+5≤2*n) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (∀ x∈P, PointOver K x) ∧ (lines P).card=m := by
  obtain ⟨P,hP,hp⟩ := hs.realize hm
  obtain ⟨F,S,D,_,he,hS,_,_⟩ := pattern_frame hp
  obtain ⟨G,hg⟩ := ha.chart
  have hu : P.image F ⊆ insert (0:ℂ) (roots (2*(q*h))) := by
    rw [he,trimmed]
    exact insert_subset_insert _ (sdiff_subset.trans hS.sub)
  refine ⟨(P.image F).image G,?_,(hp.valid.1.image_affine F).image_affine G,?_,?_⟩
  · rw [card_image_of_injective _ G.injective,card_image_of_injective _ F.injective,hP]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hg _ (hu hx)
  rw [card_lines_affine,card_lines_affine,hp.valid.2.2,hs.2.2.2.2]

end Directions.Arithmetic
